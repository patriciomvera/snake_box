import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s35676 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 855785095679164458) (lf 90117)) (node (lf 14966579351) (lf 1117024658043895920) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 918834384642457654) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 1103486373719425066) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (node (lf 88859811120685952419553286) (lf 864785690750451752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480325) (lf 1117019159478976570) (lf 15906480325) (lf 15906480325)) (node (lf 16040878283) (lf 6125039683181291503624) (lf 16040878283) (lf 16040878283))) (node (node (lf 1204243) (lf 94567060111404) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1035951066443415592) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 9150611998930776129622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 7010483400919983849484) (lf 2040053) (lf 2040053))) (node (node (lf 14564139145) (lf 123154631229498) (lf 14564139145) (lf 14564139145)) (node (lf 3959775259) (lf 9372026947921477763116) (lf 3959775259) (lf 3959775259)) (node (lf 121510733439179) (lf 1103489670777962516) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3293515) (lf 999907981276201030) (lf 1138823)) (node (lf 12953329823) (lf 7822194192156302082076) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182341) (lf 8486511180285328752694) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 134704671424600) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 85764591550475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 131948911951912) (lf 3288670245) (lf 3288670245)) (node (lf 14966972619) (lf 8855401031261475225664) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 7969741112153366380552) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 105557411659787) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 864785690750517292) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 9372063005305799114848) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 6272586620770541846548) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 981890281211904064) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 125351036928052) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1103492969447112726) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 7084369465202851627036) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1035933474257109050) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 56631493189671) (lf 1103503968053215306) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 1080949681804935196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 123151745237032) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 8265096220299510841420) (lf 16175079569) (lf 16175079569)) (node (lf 132507192058031) (lf 7969849198544423469064) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256777044238822162438) (lf 136348502523956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1387137825643986964) (lf 864785690750566444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 1103478674856214536) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 5903651740395191353366) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397525) (lf 1080980466318344203) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287656622) (lf 963886874261880884) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105785658228184424395685918) (lf 1103473178908606496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 7305766427282834440228) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698537163) (lf 1117010363385823290) (lf 14698537163) (lf 14698537163)) (node (lf 8121016421) (lf 6051207670890045292552) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187857) (lf 116557561364520) (lf 1187857) (lf 1187857)) (node (lf 1062946280693858444) (lf 963886874261880872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 8486529211176512684116) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 14563860629) (lf 1080963973643681803) (lf 14563860629) (lf 14563860629)) (node (lf 105015642742935) (lf 8486421102795223040044) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 134702523580428) (lf 15101272277) (lf 15101272277)) (node (lf 1148553160883421374) (lf 7969786155846221561878) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228128799) (lf 1117012563415990362) (lf 4228128799) (lf 4228128799)) (node (lf 106115221553312) (lf 1144034160575987764) (lf 106115221553312) (lf 106115221553312)) (node (lf 9371954918371161194702) (lf 1103490771363348516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3244337) (lf 909828290939273254) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 7969903260431649685546) (lf 155659)) (node (lf 35736342749213) (lf 85765396955164) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953940561512599404548) (lf 7527136373262611120182) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 1103503965905731626) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3187075) (lf 352267) (lf 352267)) (node (lf 819750800901554310) (lf 1080958476085461032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 7822338327135587500096) (lf 1695823) (lf 1695823)) (node (lf 130857723248842) (lf 6272631650169745866760) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10134659219) (lf 94567328596012) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 9150666042126304673878) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878684649324680) (lf 126452897726522) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 483373) (lf 963870381587218484) (lf 483373) (lf 483373)) (node (lf 122610245001371) (lf 1103503964429336596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7969741122048971030554) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3375445) (lf 999917876880851032) (lf 1204363)) (node (lf 12953329821) (lf 85765799706652) (lf 12953329821) (lf 12953329821)) (node (lf 12027664488512300269574) (lf 9371972910223507357750) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 130307497435301) (lf 1103490773108179006) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6346382602072256233604) (lf 819740903148535836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 864791188308672552) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 69826572574823) (lf 8191120055436793167880) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537312403) (lf 116557561364532) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026328720) (lf 981879282806980652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 6272613642368306118676) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590655615114) (lf 1116998270033264704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96111964126363120197550110) (lf 139646432919604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832738461) (lf 1103469879971020826) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 7969903254934091546656) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 11476967587) (lf 963856087936090140) (lf 11476967587) (lf 11476967587)) (node (lf 1630345) (lf 1117004865827602490) (lf 1630345) (lf 1630345)) (node (lf 127008828350631) (lf 5460866824533992112136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 9060122664) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 136347495383080) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 9150548943038434689100) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 8191246156226359771144) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 100064618299446) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 1080958476085575724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498068) (lf 1103490769484300296) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69826438225983) (lf 6125057705276382412822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88521223348365) (lf 981902375839809622) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019320927797406) (lf 1080980466318344244) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862875) (lf 1103486373048336416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162407) (lf 8191327236412815376420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3260783) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1117012562409111610) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121016361) (lf 7305586267904576503816) (lf 8121016361) (lf 8121016361))) (node (node (lf 2214731785) (lf 125353386082344) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1080980466318344232) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 8855473099850629562452) (lf 48933972369429) (lf 48933972369429)) (node (lf 1666396739890462770) (lf 7969660049559096819724) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416376969) (lf 105557411708939) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 7896161321232462676012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885013) (lf 1103492968776024076) (lf 16711885013) (lf 16711885013)) (node (lf 3227907) (lf 7453376400973216923670) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1117015862219309152) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1117015860944044084) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918370892693662) (lf 1103512761596231716) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3473717) (lf 7231979452087373643814) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7969849220534656024624) (lf 548883)) (node (lf 10625756950164884652048) (lf 1026906483658653724) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289283) (lf 9150449851752004452406) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876195) (lf 1103489672657010736) (lf 1876195) (lf 1876195))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 8486322024707295297670) (lf 3892740136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 9371864829330008408128) (lf 6375989319) (lf 6375989319)) (node (lf 130857051963562) (lf 7305649318299359805448) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403111059) (lf 1035922481624170540) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 1080990361923141672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 9371972930014716657754) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 7969885229540465754124) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 131950724382778) (lf 50031738724379) (lf 50031738724379)) (node (lf 532509) (lf 1116992771199516724) (lf 532509) (lf 532509)) (node (lf 999920078253801626) (lf 1103472078725873686) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 972878684917268506) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3359063) (lf 8191246185913173721150) (lf 1597587)) (node (lf 123708011454621) (lf 981870486713958428) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 9372026953419035902006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 1103500669115629636) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 139275) (lf 864776899690758172) (lf 139275) (lf 139275)) (node (lf 10994520702001000833034) (lf 1026920777309929512) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1974479) (lf 9150611986836148224064) (lf 1974479) (lf 1974479)) (node (lf 110621361578709332299202606) (lf 7969786148149640167432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295474325) (lf 119856096297012) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 1080958476085526572) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 1103458883646619656) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 6494001592850987663380) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143888236565) (lf 963886877550231636) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 981890277923356724) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701915) (lf 1103478676064174106) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 828753601907441700) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 1035913683047759900) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 1035944469373550650) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805189808295) (lf 6493884492663606050824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 100059182333963) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1008911876090232872) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 8412679184486756958292) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 5534689831825006821388) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 954863185889493046) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091751) (lf 8043645201829859950636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956297300) (lf 1103512759717183496) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 140204310388959) (lf 828753600967917590) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 720662262378037388) (lf 1035945571099918422) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691389105) (lf 1026938369496236084) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 1103500666699710496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 8191120071929467584550) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738507) (lf 1080987063388209210) (lf 14832738507) (lf 14832738507)) (node (lf 8121098281) (lf 6125012661583527231496) (lf 8121098281) (lf 8121098281))) (node (node (lf 10805715085) (lf 126453166161960) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 1026938369496236072) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 8412697199984778100822) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219))) (node (node (lf 12416458901) (lf 116553870163979) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651826838) (lf 8412679162496524402732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040025) (lf 1103466581033435156) (lf 2040025) (lf 2040025)) (node (lf 3293443) (lf 8191264178321450680342) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 1117018060974129252) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1144039658134208564) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818520) (lf 1103486373450989606) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408183) (lf 8191210143922015158310) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 8781623053369664536624) (lf 1138821)) (node (lf 10625756967207516209168) (lf 1144000075715117084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369674949) (lf 8486466144289054965814) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1103503966308384816) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 26940786663433) (lf 119852807651368) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 9371900858127027437632) (lf 1695943) (lf 1695943)) (node (lf 1941677) (lf 828753600028393480) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 9060171828) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 1144046255204073512) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151174) (lf 9150612004428334268512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 5682272796012252938260) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 139647037456442) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 116553870164020) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 134702523662358) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8781623041275036631066) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3227993) (lf 8781623065464292442182) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1080949679992504348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14430101703) (lf 963875879145439290) (lf 14430101703) (lf 14430101703)) (node (lf 7449927751) (lf 1103500669249847366) (lf 7449927751) (lf 7449927751))) (node (node (lf 253963) (lf 1026906486007955484) (lf 253963) (lf 253963)) (node (lf 11745452195) (lf 105557411708968) (lf 11745452195) (lf 11745452195)) (node (lf 1679505) (lf 9150666030031676768320) (lf 1679505) (lf 1679505)) (node (lf 16175194319) (lf 972878683709308936) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 125351036878859) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 7084369473998944649260) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1103469878763061256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708437688) (lf 8191246162823429537812) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888187405) (lf 1008922874092453972) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 1080969471201902644) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 1103490770692259866) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 7969759141945038684196) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1008923970718318650) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108012517094375590) (lf 6124985639985762959368) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 9328607272) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 1116998268757737512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 8265123246295321624660) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 6124985642184786214924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026205551422750854) (lf 1008906381418037302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 9371810775139363586092) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 1103469879031496716) (lf 14564384981) (lf 14564384981)) (node (lf 140204243271902) (lf 8191102048734865047574) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 990879889489035404) (lf 1117010364661170262) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 869299194036617376) (lf 1144031961552699444) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202699612367) (lf 1103478676735262756) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 8191147093527231856678) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3539315) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 9372062967922403770396) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 1080989262411497530) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068057128) (lf 7305604282303086018568) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 1187977) (lf 136348770959400) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 1144031961552699432) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 8855446079352376918102) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795))) (node (node (lf 14564139157) (lf 119855827861562) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 9150611975841031946284) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 1103475377126588436) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1117019160485757030) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1117024657037197364) (lf 15235342531) (lf 15235342531)) (node (lf 15101321437) (lf 1103503965637296166) (lf 15101321437) (lf 15101321437)) (node (lf 3211583) (lf 8191327237512327004198) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 891813892698193962) (lf 155653)) (node (lf 14966841503) (lf 1117024658312331376) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1026920777309962294) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1103489672254357546) (lf 15101304993) (lf 15101304993))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 918828887084204072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 1144040757645852730) (lf 13758931085) (lf 13758931085)) (node (lf 16040878251) (lf 7969714090555602108424) (lf 16040878251) (lf 16040878251))) (node (node (lf 1543675923) (lf 94561490010123) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1080987063388209192) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 9371972927815693402198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007269) (lf 7969732107153134878732) (lf 2007269) (lf 2007269))) (node (node (lf 828750302433935496) (lf 125353386082362) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638576050203) (lf 100059450884148) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 1103490770289606676) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 7010510430214329516058) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3342667) (lf 1071965575314260038) (lf 1204359)) (node (lf 15100813471) (lf 8412490002516081475612) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 8486529194683838267446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 134705074077790) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 85770967089180) (lf 95118293082253) (lf 95118293082253)) (node (lf 2751766537) (lf 136347495333928) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8265123235300205346880) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 8191102041038283653128) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801122309) (lf 105562444922932) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 918828887084269612) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441649815) (lf 8855473108646722584676) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 828747003763834900) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 1008911878976176192) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956063) (lf 126450682773556) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304989) (lf 1103500666028621846) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 7305658338692754096160) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 9371765730346996776988) (lf 3422871587) (lf 3422871587)) (node (lf 1630405) (lf 1080969471201902650) (lf 1630405) (lf 1630405)) (node (lf 61029808136231) (lf 1103512764146368586) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 125351036928040) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069697327248) (lf 9150539935839179931724) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140203907735759) (lf 8191210127429340741640) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777044239291965446) (lf 136347495333899) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 981879282807029804) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 134702523547656) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 6125012669280108625942) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287656606) (lf 1008922871206674484) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 105785658223678075989245982) (lf 1103475377931894816) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 7969849213937586257956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3342697) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 8265105201110486532124) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 1026940568519524410) (lf 14698504387) (lf 14698504387)) (node (lf 6913040425) (lf 6124994647185017716744) (lf 6913040425) (lf 6913040425))) (node (node (lf 1140957193) (lf 117656804573224) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1008922871206674472) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 8855464092651374805076) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091))) (node (node (lf 10805764233) (lf 1116992772206690358) (lf 10805764233) (lf 10805764233)) (node (lf 135802505322663) (lf 8855355984270085161004) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 1103486371706159116) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1117012563684425818) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1026943867054456884) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 1103492970386636836) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260721) (lf 972878685722574886) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 855785096081817648) (lf 286731)) (node (lf 53328528777233) (lf 85765799608348) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940565910645915652) (lf 8412580088802280210486) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040483) (lf 1103512761998884906) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3219847) (lf 614411) (lf 614411)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8043699256020504772672) (lf 5302214727) (lf 5302214727)) (node (lf 130857723248810) (lf 6493992579054663139336) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403094675) (lf 918828891043889196) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1080989262411497512) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 9372026971011221946454) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7969759128750899150860) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320429704) (lf 126450682773515) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 483357) (lf 1026920777309929524) (lf 483357) (lf 483357)) (node (lf 120410684874907) (lf 1103512760522489876) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8191102050933888303130) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1071975470918910040) (lf 1335435)) (node (lf 15100813469) (lf 864776894657495068) (lf 15100813469) (lf 15100813469)) (node (lf 12027736546106338197510) (lf 8855473083357955145782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260036) (lf 1103500668712976446) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7526974222789667537028) (lf 85770967138332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32438613270563) (lf 954863182198259752) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695949) (lf 8855446067257749012544) (lf 1695949) (lf 1695949)) (node (lf 13503584177088541540398) (lf 828759097586614280) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14295408787) (lf 117656804573236) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 1008900880973856812) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 9372026978707803340900) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 828750302298767380) (lf 16577781975) (lf 16577781975))) (node (node (lf 981870491076804746) (lf 1035940073810214988) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251527134608856825886) (lf 918839882200645684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8265136760400524181660) (lf 1103472078994309146) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3277079) (lf 8191327234213792120864) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 981870486714007580) (lf 12013838499) (lf 12013838499)) (node (lf 1777861) (lf 963886874261880890) (lf 1777861) (lf 1777861)) (node (lf 135805726941383) (lf 5534653800828964536328) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3489988619) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 139646432919592) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 9150593979034708475980) (lf 5704933443) (lf 5704933443)) (node (lf 16040911023) (lf 7969903241739952013320) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 100059450884107) (lf 14429642899) (lf 14429642899)) (node (lf 11437512780695877238806) (lf 1116987273641410604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346977364) (lf 1103492968507588616) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1720444884563640414) (lf 7305649325995941199894) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506840682645) (lf 1008923973335646294) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 1117009263874179124) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 1103489671583268896) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 9150593952646429409308) (lf 125905692565637) (lf 125905692565637)) (node (lf 182524098199620) (lf 1144034160575987770) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121098341) (lf 7453160220494521352200) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288473609) (lf 125351036780555) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 9150621005030519259220) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669))) (node (node (lf 14563860617) (lf 105562444922938) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925158) (lf 8265096202707324796972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950553) (lf 1103500665357533196) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 8191246163922941165590) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1144037459715145824) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 1035953265466703924) (lf 6644359235) (lf 6644359235)) (node (lf 9371950412022486253726) (lf 1103475378334548006) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506485) (lf 7305766428382346068006) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7969885249331675054128) (lf 548899)) (node (lf 10625756967207516225564) (lf 1035913683047612444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182403) (lf 8412670160794827784246) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103490772168654896) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 26940786663461) (lf 105557411659816) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 7896161332227578953792) (lf 7449731143) (lf 7449731143)) (node (lf 1974509) (lf 7969732104954111623176) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 100064618266676) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 1117019159478976552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 9372063002007264231514) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 7969903243938975268876) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738740763) (lf 136348502523962) (lf 50031738740763) (lf 50031738740763)) (node (lf 434221) (lf 1144014369366392884) (lf 434221) (lf 434221)) (node (lf 990912328639266970) (lf 1103473178237517846) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 8191210137324945391642) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3424599) (lf 8191327250706466537534) (lf 1597603)) (node (lf 12953329809) (lf 1008892084880834588) (lf 12953329809) (lf 12953329809)) (node (lf 13893165251) (lf 9372062982216054931510) (lf 13893165251) (lf 13893165251)) (node (lf 1099008066820014244) (lf 1103503967650562116) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 253969) (lf 918820094950866972) (lf 253969) (lf 253969)) (node (lf 10994520702000933650442) (lf 1035927976698888232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079631) (lf 9371972915721065496640) (lf 16175079631) (lf 16175079631)) (node (lf 13503584176538181550126) (lf 8191147077034557440008) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14295408773) (lf 123154362794036) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 1116987273641361452) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1103463281693196296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 963886877818667092) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 1008911876090232884) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 134702523695130) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 7010510435711887654948) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 1080949679992553500) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1080980466318344250) (lf 1663051) (lf 1663051)) (node (lf 1108016365720846534) (lf 7305541231908302716936) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 100064886702120) (lf 1302663) (lf 1302663)) (node (lf 130304007577765) (lf 1026926274868150312) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 5682263784414951669772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488019) (lf 963870384875814966) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 8412580083304722071596) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509781) (lf 1103463281961631756) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388927) (lf 7010510428015306260502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489084564) (lf 1080981567373705302) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115691389089) (lf 1035945568885194804) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 1103503965234642976) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (node (lf 125355399856260) (lf 9371972895929856196636) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480331) (lf 1117015860944044090) (lf 15906480331) (lf 15906480331)) (node (lf 1621361844068073572) (lf 6272586614173472079880) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 11879456909) (lf 131948911853579) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 1035945568885194792) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 9150566962934502342742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023651) (lf 7969669056758351577100) (lf 2023651) (lf 2023651))) (node (node (lf 14563942549) (lf 116557561364538) (lf 14563942549) (lf 14563942549)) (node (lf 9076653868811560468630) (lf 8412724198492798189612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1103469879568367636) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 8191327228716233981974) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 1080990361923141684) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 1103489671985922086) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424567) (lf 7969885243834116915238) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 891817192172601406) (lf 1204357)) (node (lf 10805829789) (lf 774704901304713244) (lf 10805829789) (lf 10805829789)) (node (lf 14295801989) (lf 9150548930943806783542) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 85771235328007) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670247) (lf 123151745187880) (lf 3288670247) (lf 3288670247)) (node (lf 1827023) (lf 8043744292016778559552) (lf 1827023) (lf 1827023)) (node (lf 16175177957) (lf 7010510420318724866056) (lf 16175177957) (lf 16175177957))) (node (node (lf 7748434236364146507923) (lf 3892740107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 1144050653250650152) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151126) (lf 9371972933313251541088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7969669061156398088212) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 139647305891898) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 117653516009524) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 1103486372377247766) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 6125057710773940551712) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 8191327257303536304202) (lf 1409359877)) (node (lf 1335331) (lf 1116978477548339228) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 981890277923356730) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 1103503967784779846) (lf 7449927719) (lf 7449927719))) (node (node (lf 385055) (lf 1026906486276390940) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 116553870164008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1974497) (lf 9372026958916594040896) (lf 1974497) (lf 1974497)) (node (lf 16175194287) (lf 999900281473581064) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447049751) (lf 126452897726516) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 8412535047308448284716) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1103472077786349576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 7969903248337021779988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214830101) (lf 1026937272333533268) (lf 2214830101) (lf 2214830101)) (node (lf 140200551833775) (lf 1116998268757737524) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 1103500666297057306) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 828759099465662500) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 29139809902627) (lf 9371810766343270563868) (lf 29139809902627) (lf 29139809902627)) (node (lf 12175256455500754599946) (lf 1026938369496236090) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720617126) (lf 6493920521460625080328) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 105562444922920) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 1144019866924613672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 6272559594774731063308) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805764245) (lf 1026920779927552054) (lf 10805764245) (lf 10805764245)) (node (lf 105015642841255) (lf 7822338316140471222316) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 1103472078054785036) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243271870) (lf 7305676347593705472022) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1302559) (lf 1144031962157006934) (lf 1302559) (lf 1302559)) (node (lf 106115624272048) (lf 1026940568519524404) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202699612319) (lf 134702523777060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1188972292462395396) (lf 3252619) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 88858040197222780681601030) (lf 94561490010152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 1117018059967332410) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960203) (lf 7453178234893030866952) (lf 16040960203) (lf 16040960203))) (node (node (lf 11879587985) (lf 139647037456424) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 1026940568519524392) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 9150593984532266614870) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 7010456379322219577356) (lf 1859763) (lf 1859763))) (node (node (lf 12416458889) (lf 119852807700491) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 9371972904725949218860) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 1103478675661520916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1144046255204073524) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 1103512761730449446) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244351) (lf 8781623047872106397734) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 972878685991010346) (lf 286725)) (node (lf 8191210140627843104918) (lf 1144050653854679160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565911115702338) (lf 1035927976698921014) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15101272225) (lf 1103490771766001706) (lf 15101272225) (lf 15101272225))) (node (node (lf 106507) (lf 3506553) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 1026915279751708712) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738445) (lf 1117024657037197370) (lf 14832738445) (lf 14832738445)) (node (lf 16040681643) (lf 8191075019440519381000) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812111379) (lf 94567328546860) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1117015860944044072) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 9150621006130030886998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007253) (lf 6272640659568023879692) (lf 2007253) (lf 2007253))) (node (node (lf 972865490509791368) (lf 125351036928011) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532539) (lf 864791188308672564) (lf 532539) (lf 532539)) (node (lf 122610245066955) (lf 1103492969312894996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 7305658335394219212826) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3391821) (lf 972888582535184458) (lf 1335431)) (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 1603336999258325028) (lf 134706147819630) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293049477) (lf 85765396856843) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670217) (lf 139646432870440) (lf 3288670217) (lf 3288670217)) (node (lf 14966972615) (lf 8486484164185122619456) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 8781397851398063046664) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836931262867980292) (lf 116557292929076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 864788446912544912) (lf 954857684640104492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976631495) (lf 9150621013826612281444) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783975) (lf 7010456383720266088468) (lf 17114783975) (lf 17114783975))) (node (node (lf 711654513434574986) (lf 1026926277485690944) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 131948912001076) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 1103503964563554326) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 7969741125347505913888) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 864776894657544220) (lf 6644097059) (lf 6644097059)) (node (lf 13356277897) (lf 1116998268757737530) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 1103503968992739416) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 126450682773544) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8265105227498765598796) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 7305793433487435923464) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517546408279781031942) (lf 136348770959412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1008900880973905964) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1103486371437723656) (lf 66526963769431) (lf 66526963769431)) (node (lf 16376496348) (lf 7010456384819777716246) (lf 16376496348) (lf 16376496348))) (node (node (lf 86322065875085) (lf 1117009265149542484) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287591070) (lf 1026937269984591924) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025195735) (lf 1103478676466827296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 7969885242734605287460) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 8412679153700431380508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8043708269824413548682) (lf 1035947767908483130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121098343) (lf 6272568599774962565128) (lf 8121098343) (lf 8121098343))) (node (node (lf 2214731789) (lf 119855827861544) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1026937269984591912) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 9150611997831264501844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 7305577262904345001996) (lf 811059) (lf 811059))) (node (node (lf 12416458903) (lf 1144014369970962486) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 9150503889449974857772) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 1103489670241091596) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 999900282413105174) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1144034161180262490) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1035951066443415604) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194654) (lf 1103500666968145956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3309873) (lf 999900283486847014) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 891813893100847152) (lf 548875)) (node (lf 53330676293661) (lf 963856087935942684) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 8486367065097252634678) (lf 14295802051) (lf 14295802051)) (node (lf 6913024035) (lf 134702523875376) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 1035927981061849222) (lf 1144008871808172072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 8265060184905422045248) (lf 6375989323) (lf 6375989323)) (node (lf 130857723052202) (lf 828752500516749320) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013707411) (lf 918828891312324652) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 1117018059967332392) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 9372062999808240975958) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320413320) (lf 126453166161978) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 532533) (lf 1035927976698888244) (lf 532533) (lf 532533)) (node (lf 999920078253867210) (lf 1103466581167652886) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7969786158045244817434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3424597) (lf 7305793463174249873470) (lf 1597579)) (node (lf 106113677893777) (lf 954848888547082268) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736550504384708614) (lf 9150620988537844842550) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820260004) (lf 1103503967247908926) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7527046280383705464964) (lf 85765799510027) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 963870381587218472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101190349) (lf 8486529200181396406336) (lf 15101190349) (lf 15101190349)) (node (lf 13503521126143398363182) (lf 7010555456314998652936) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108525670547) (lf 119855827861556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564880016) (lf 1026915279751774252) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976533143) (lf 9150666050922397696102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590588432522) (lf 1117004866834595916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608588390430) (lf 954868679756480564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 1103473178505953306) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8781623044573571514400) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 1008892084880883740) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 1008922871206674490) (lf 1613961) (lf 1613961)) (node (lf 135805726941351) (lf 5682227753418909384712) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 9328558120) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 963875879145439272) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 8043744303011894837332) (lf 5704933395) (lf 5704933395)) (node (lf 17114718415) (lf 8191264170624869285896) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282224791) (lf 100064886734902) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 1144008871808286764) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 1103500665089097736) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1720444884563640382) (lf 7969732112650693017622) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 121506840682637) (lf 1008923973604081750) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 1144030862041055284) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 1103490771094913056) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227943) (lf 7010528451209908797478) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 94569074278532) (lf 8486529180390187106332) (lf 94569074278532) (lf 94569074278532)) (node (lf 182524098150412) (lf 1026943867054456890) (lf 182524098150412) (lf 182524098150412)) (node (lf 7584129065) (lf 8191029983444245594120) (lf 7584129065) (lf 7584129065))) (node (node (lf 3288604689) (lf 125353654517800) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1144030862041055272) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267))) (node (node (lf 14564139159) (lf 112159246352442) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 1103512759985618956) (lf 1843417) (lf 1843417)) (node (lf 3260675) (lf 8781541974282720559126) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1080989262411497524) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1103478676869480486) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7453340380972290916390) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7969903263730184568880) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 1080949679992406044) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867589) (lf 8486457137089800208438) (lf 14295867589) (lf 14295867589)) (node (lf 15369789603) (lf 1103492971191943216) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 22542605918217) (lf 116553870114856) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 1941733) (lf 6272640657369000624136) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 100059182432267) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 1144040757645852712) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 47834326425623) (lf 8486529217773582450784) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 8191327223218675843084) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 136347495383051) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434205) (lf 105557411708980) (lf 434205) (lf 434205)) (node (lf 999919527894007962) (lf 1103475377260806166) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7969903251635556663322) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7969903275824812474438) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1026906483658752028) (lf 15100813457) (lf 15100813457)) (node (lf 14430036163) (lf 918839882200645690) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 1103512763743715396) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 954848891969896476) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 1080963973643681832) (lf 11745468587) (lf 11745468587)) (node (lf 1843405) (lf 8855473088855513284672) (lf 1843405) (lf 1843405)) (node (lf 16175194343) (lf 891813890416492552) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 123154631229492) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 1144008871808237612) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1103464381204840456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716307161176) (lf 7305658332095684329492) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830107) (lf 981901276059746388) (lf 2214830107) (lf 2214830107)) (node (lf 140200686117047) (lf 1026926274868150324) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701911) (lf 1103486372645683226) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 1116978477548388380) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1117009263874179130) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720846502) (lf 7969624018563054534664) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 9060171816) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 1035933474257109032) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 8855401042256591503444) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 981884783385329718) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 8486367059599694495788) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 1103464381473275916) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 7305658333195195957270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 990879889489084556) (lf 1080981565829988363) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691323553) (lf 1080981565829988404) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 1103473179177041956) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162411) (lf 7010555472807673069606) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3391859) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1026915284114751620) (lf 8855473069064303984668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980237) (lf 1144037459110920250) (lf 13758980237) (lf 13758980237)) (node (lf 1621357445350457384) (lf 6493947543058389352456) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 1187981) (lf 131950724382760) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1080981565829988392) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 8412724221582542372950) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 12416360585) (lf 117656804573242) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 8486529189186280128556) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1144039659006836836) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1117019159478976564) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818464) (lf 1103490771497566246) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522871) (lf 8191246172719034187814) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 972881985465417790) (lf 1335429)) (node (lf 106113677910173) (lf 774704901707366428) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369543813) (lf 9371909859828724056118) (lf 15369543813) (lf 15369543813)) (node (lf 1859779) (lf 134703329247300) (lf 1859779) (lf 1859779))) (node (node (lf 80999653353768227677749252) (lf 136348502523915) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 125351036878888) (lf 2751782921) (lf 2751782921)) (node (lf 1958095) (lf 8265105220901695832128) (lf 1958095) (lf 1958095)) (node (lf 16175177933) (lf 7305658325498614562824) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 9328607284) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 819749693805723692) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 9150621011627589025888) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114800375) (lf 8191029990041315360788) (lf 17114800375) (lf 17114800375))) (node (node (lf 87421711769747) (lf 954868683447631936) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244527) (lf 119852807700532) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853149) (lf 1103489670912180246) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 6272640670563140157472) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3342681) (lf 8781623067663315697738) (lf 2483101701)) (node (lf 2617548835) (lf 1144000075715215388) (lf 2617548835) (lf 2617548835)) (node (lf 15503909063) (lf 1008911876090232890) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1103512763877933126) (lf 6912794663) (lf 6912794663))) (node (node (lf 647199) (lf 1035913685262712860) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 117653516009512) (lf 1417261) (lf 1417261)) (node (lf 1843345) (lf 9372062987713613070400) (lf 1843345) (lf 1843345)) (node (lf 140203907735783) (lf 7305766411889671651336) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256632915856606773254) (lf 126450682724363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100067571941522) (lf 9150404810258172526636) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798001593970114710) (lf 1103473177297993736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905573990584) (lf 8191327227616722354196) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214830093) (lf 1026937272601968724) (lf 2214830093) (lf 2214830093)) (node (lf 140200551833759) (lf 1144019866924613684) (lf 140200551833759) (lf 140200551833759)) (node (lf 105784551419033653416149022) (lf 1103503964831989786) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698520779) (lf 1035945568885194810) (lf 14698520779) (lf 14698520779)) (node (lf 9076870067985174806694) (lf 8191020976244990836744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 116557292929064) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 1035940071326973992) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 16175177905) (lf 6493920523659648335884) (lf 16175177905) (lf 16175177905))) (node (node (lf 10134659209) (lf 1035927978913873974) (lf 10134659209) (lf 10134659209)) (node (lf 105015642841239) (lf 7896125292435443646508) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777879) (lf 1103475376589717516) (lf 1777879) (lf 1777879)) (node (lf 140204243140798) (lf 7969759134248457289750) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846491) (lf 1144031961552699403) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272032) (lf 1080983764853276724) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202699579599) (lf 1103486373316771876) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292932182022) (lf 3375481) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 88859811084653856798556166) (lf 819749693805658152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 1144039658134208570) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960171) (lf 8191047997842755108872) (lf 16040960171) (lf 16040960171))) (node (node (lf 1319057) (lf 139646432772107) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 1035947767908483112) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 8486529212276024311894) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 14563942537) (lf 119856096297018) (lf 14563942537) (lf 14563942537)) (node (lf 136352328261814) (lf 9150620983040286703660) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 134702523645972) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 7010483408616565243930) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1144040758250029158) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1144050653250650164) (lf 15235375299) (lf 15235375299)) (node (lf 15101321433) (lf 1103478677137915946) (lf 15101321433) (lf 15101321433)) (node (lf 3277119) (lf 8781650069469870669862) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7969885246033140170794) (lf 548869)) (node (lf 1318945) (lf 1144050654123114616) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 1116992771199549494) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714764448) (lf 1103500667370799146) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 221195) (lf 3539321) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 1035922479140667432) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906480269) (lf 1144050653250650170) (lf 15906480269) (lf 15906480269)) (node (lf 15235375275) (lf 6125057697579801018376) (lf 15235375275) (lf 15235375275))) (node (node (lf 1812127763) (lf 94561892663307) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1144037459110920232) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 9371981935014948159574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 6494001588452941152268) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 125353654517818) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 483381) (lf 954863182198259764) (lf 483381) (lf 483381)) (node (lf 122610245066907) (lf 1103500665894404116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 7453232287984164061210) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1071967774337515594) (lf 1597575)) (node (lf 10805813393) (lf 819740897712701468) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883331) (lf 9150611981338590085174) (lf 56630687883331) (lf 56630687883331)) (node (lf 125909316706469) (lf 1103489673596534846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552966797) (lf 85771235524636) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 100059450884136) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8855419045659984740416) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7305676339897124077576) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 116553870114827) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880044) (lf 963864884029063212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631447) (lf 9371981942711529554020) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783959) (lf 6125039689778361270292) (lf 17114783959) (lf 17114783959))) (node (node (lf 8043492070650799079562) (lf 1035933476740448320) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705567) (lf 136347495383092) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832803997) (lf 1103512760656707606) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 8191102054232423186464) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (node (lf 11208532131) (lf 954848888547131420) (lf 11208532131) (lf 11208532131)) (node (lf 1777863) (lf 1144019866924613690) (lf 1777863) (lf 1777863)) (node (lf 131407143526567) (lf 1103512765085892696) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 94567328481320) (lf 1302673) (lf 1302673)) (node (lf 3288702989) (lf 131948912001064) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 8486466156383682871372) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7453376393276635529224) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546515) (lf 139647037456436) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578662) (lf 1026915279751823404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087))) (node (node (lf 121506572230805) (lf 981902375571374166) (lf 121506572230805) (lf 121506572230805)) (node (lf 9371810785588483047582) (lf 1035944469373550644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195727) (lf 134702523744288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 7969903257133114802212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 9150548916650155622428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1080983764853276730) (lf 1679437) (lf 1679437)) (node (lf 7584145449) (lf 7010438362724686807048) (lf 7584145449) (lf 7584145449))) (node (node (lf 3288473613) (lf 123151745089547) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1035944469373550632) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 9371972926716181774420) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7453151215494289850380) (lf 679987) (lf 679987))) (node (node (lf 14563942551) (lf 105562176487482) (lf 14563942551) (lf 14563942551)) (node (lf 135801968320663) (lf 9371864818334892130348) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777877) (lf 1103490769752735756) (lf 1777877) (lf 1777877)) (node (lf 3195139) (lf 8191210135125922136086) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1080987063388209204) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1103503965503078436) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391797) (lf 1071957877524906022) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 972878686393663536) (lf 286739)) (node (lf 10625612834976808796176) (lf 1008892084880736284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369543875) (lf 8855301946572114755638) (lf 15369543875) (lf 15369543875)) (node (lf 15504023779) (lf 1103486374122078256) (lf 15504023779) (lf 15504023779))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 1035927981531652230) (lf 100059182432296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 8486421113790339317824) (lf 7449731147) (lf 7449731147)) (node (lf 129757540335786) (lf 7010501413119470108680) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161191059) (lf 1026915282100977708) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 1144039658134208552) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 8412724223781565628506) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 891813890684928012) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 131948912001035) (lf 1269787) (lf 1269787)) (node (lf 532525) (lf 1080963973643681844) (lf 532525) (lf 532525)) (node (lf 999920078253867162) (lf 1103469879702585366) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 855785094605422618) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7969885257028256448574) (lf 1335443)) (node (lf 123705863938193) (lf 963856087936040988) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504854511622) (lf 9371981917422762115126) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099004218327990436) (lf 1103490773510832196) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046286980976582794) (lf 85771235573788) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10994466657705893576714) (lf 1008906378532012072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1843407) (lf 8855464081656258527296) (lf 1843407) (lf 1843407)) (node (lf 13503584177088541343790) (lf 7305703361494888349704) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10537312389) (lf 119852807651339) (lf 10537312389) (lf 10537312389)) (node (lf 1080969475564863632) (lf 1035922479140732972) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653068439) (lf 9372063008604333998182) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 6272640663966070390804) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 963875879145439284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1103475377529241626) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 6494001601647080685604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 1026906483658801180) (lf 11476983971) (lf 11476983971)) (node (lf 1777801) (lf 1026937269984591930) (lf 1777801) (lf 1777801)) (node (lf 131407143297191) (lf 6124949611188743929864) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 100064618266664) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 981890277923356712) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107619411) (lf 8265105231896812109908) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 8191327221019652587528) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429708439) (lf 954863185621057590) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549304248956297302) (lf 1103503963624030216) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1720444884563509310) (lf 6494001593950499291158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 121506572181645) (lf 1026938371845161046) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362477601) (lf 1008923970718318644) (lf 4362477601) (lf 4362477601)) (node (lf 123710025162911) (lf 1103492970118201376) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260711) (lf 7453250308979743342630) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 125355869642914) (lf 8855464061865049227292) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980293) (lf 1035951066443415610) (lf 13758980293) (lf 13758980293)) (node (lf 8120999977) (lf 6051225685288554807304) (lf 8120999977) (lf 8120999977))) (node (node (lf 9731940489) (lf 126452897726504) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1008923970718318632) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 8265123247394833252438) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007251) (lf 5682272791614206427148) (lf 2007251) (lf 2007251))) (node (node (lf 10805747849) (lf 116557292929082) (lf 10805747849) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 8265105209906579554348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 1103464382010146836) (lf 16711950553) (lf 16711950553)) (node (lf 3285391) (lf 7969903249436533407766) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 1080989264223535204) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1117018059967332404) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 134702523793446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 7969849215037097885734) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8191327243009885143088) (lf 1106053)) (node (lf 10625756967207516225552) (lf 1116978477548240924) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15369609413) (lf 8412679167994082541622) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 1103500667773452336) (lf 1892579) (lf 1892579))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 2751782949) (lf 117653515960360) (lf 2751782949) (lf 2751782949)) (node (lf 1695947) (lf 8855392024062220468288) (lf 1695947) (lf 1695947)) (node (lf 1941709) (lf 6494001586253917896712) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 100064886702132) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1117024657037197352) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 8855464099248444571744) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8781623033578455236620) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 136348770959418) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 368669) (lf 112155286782004) (lf 368669) (lf 368669)) (node (lf 15101305051) (lf 1103478675795738646) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 8191327230915257237530) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3178841) (lf 8191327255104513048646) (lf 1089541)) (node (lf 15101075617) (lf 1035913683047710748) (lf 15101075617) (lf 15101075617)) (node (lf 15503777987) (lf 954868679756480570) (lf 15503777987) (lf 15503777987)) (node (lf 6913024071) (lf 1103492972668338246) (lf 6913024071) (lf 6913024071))) (node (node (lf 647185) (lf 963856091224653852) (lf 647185) (lf 647185)) (node (lf 11611234467) (lf 1116992771199516712) (lf 11611234467) (lf 11611234467)) (node (lf 1974477) (lf 9371981922920320254016) (lf 1974477) (lf 1974477)) (node (lf 17114734831) (lf 909828288926007304) (lf 17114734831) (lf 17114734831))) (node (node (lf 954848892909928580) (lf 125353386082356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405347) (lf 819749694074175532) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1103466580228128776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 8781397857995132813332) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944730714125) (lf 1008922873824018516) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1035933474257109044) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001951) (lf 1103489671180615706) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 7969741127546529169444) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 1144000075715264540) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1144030862041055290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071983720075411622) (lf 8190984947447971807240) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 3892641803) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 1080969471201902632) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 7584210993) (lf 6051198665889813790732) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782210711) (lf 981884783653765174) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 8855301941074556616748) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043093) (lf 1103466580496564236) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203773386943) (lf 7969741119849947774998) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 990878240020267148) (lf 1117010364392734806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 1117010363385823284) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245099679) (lf 1103475378200330276) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195179) (lf 7969786164642314584102) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188959098322862084) (lf 3424627) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125355869642884) (lf 9150666010240467468316) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793849541) (lf 1035953265466703930) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621361843396968488) (lf 7010456377123196321800) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 11879456905) (lf 136348502523944) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1117010363385823272) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 8486511197877514797142) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 14563844233) (lf 117657073008698) (lf 14563844233) (lf 14563844233)) (node (lf 136902151184567) (lf 8855464070661142249516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1103473178103300116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 1080990363735162982) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1144040757645852724) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769312) (lf 1103500667102363686) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162431) (lf 7969903258232626429990) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 909835988728627270) (lf 1597573)) (node (lf 123705863954589) (lf 7084324429206577840156) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859747) (lf 134703463465030) (lf 1859747) (lf 1859747))) (node (node (lf 81000833945388945089052676) (lf 85770966990876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 126450682724392) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 8412679173491640680512) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 7453232278088559411208) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801122323) (lf 105562176487476) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 94561892728876) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 9150666047623862812768) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 6125012668180596998164) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 963875882433953856) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 123151745237044) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 1103490770423824406) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 6494001599448057430048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 819740897981153308) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 1026926274868150330) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365639) (lf 1103500669518282826) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647215) (lf 1035913685531148316) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 119852807700520) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974417) (lf 7896161338824648720460) (lf 1974417) (lf 1974417)) (node (lf 132507192058063) (lf 7453340364479616499720) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256777031044682629126) (lf 131950724382772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557072917) (lf 9371765739143089799212) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1103475376321282056) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 8781623037976501747732) (lf 2007277) (lf 2007277))) (node (node (lf 1946329101) (lf 1035944471588290644) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 1117004865827602484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 1103472079396962336) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 891813892295540772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198019) (lf 1080981565829988410) (lf 13893198019) (lf 13893198019)) (node (lf 7584145509) (lf 5682272789415183171592) (lf 7584145509) (lf 7584145509))) (node (node (lf 7600842271574581133446) (lf 116553870016523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062944631225090188) (lf 1117004865827602472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 8855446078252865290324) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 828743704692031500) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416376981) (lf 1035927979182309430) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 8412634126500250615852) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1103478675124649996) (lf 16711885015) (lf 16711885015)) (node (lf 140203706269886) (lf 7305703369191469744150) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 1117012562409111604) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699579551) (lf 1103489671851704356) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 94561892663336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832738501) (lf 1080990361923141690) (lf 14832738501) (lf 14832738501)) (node (lf 15906463915) (lf 6051252706886319079432) (lf 15906463915) (lf 15906463915))) (node (node (lf 1450129) (lf 139647305891880) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 1026943867054456872) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 8855464093750886432854) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019663920054450) (lf 828750301761896460) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14564139169) (lf 123154362794042) (lf 14564139169) (lf 14564139169)) (node (lf 4228341787) (lf 9150666019036560490540) (lf 4228341787) (lf 4228341787)) (node (lf 122610379350171) (lf 1103486372243030036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 6272640667264605274138) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1144040758518464614) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 864791188308705334) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 134702523826218) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 7969786166841337839658) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p35676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c301519385d203b41e68310a23f079c0338345223d3ce63008f38888301c422051918bce17a426d8592a31f1a6416e47db8d6e1d7a3dbc7db0f6d463687787ff90961ffa411c80110451ec644487b08fa3021407382c5008602723b8c0150ee21f428c5c103027946262278186a30f00c42115185811e07f48a2518383e6037a8c0c033084545fe123827299fb14e431c851115e633f43378d04a2fb10f429c47d78fae0aca8bdc4a50cb91e662f6821681831e64060517981fe126406f514581fe1ea624d80de8f2f018c06080630f2e21ec3d49145027945de1e6820ea2eb0c2406f80fd01ea07628b9c08921f945c6406877ca2df1ecc4075117a22e085a8b6c3e908b5439687280c0a1770bb485d516b81fe459a8b4c80f1037222c40d516781220be406f479380c601e6060879311121df403c800504ed459619080dea2c71d242e150e78182439c09f481181821e4c3cb888910f61df44088077000e10a28b0c0ff22bf01bc17d80dea2bb08dc1ef515b81fe037a8acc3452191455e1a290fca2ab0d0c1e451538c4209c28a8c0390141453e3c087d8a28703ac2459142a29b03ac248863d22851e763ce80c0a2971d241d7514980c604fa8a3c39b041d45161a18288a2870a943b5c0630ed545063c980c084ef09dc13e4875911a21d43744aa7873e2a9a89fc063052a00f403a513d8f021f8289dc0e905320b9c864513980c600fc03b5137879a0c5289ac1db018e03643a486b1075a1b541e5832ca193018c877884b0fa209ec0078005219143be03187850f5a43ba872d0e505011ff643587fca2670bf48515131a1d21ed23eec84b0fb9202643d8808a25f092416e48179002205a896c057059a44ae124826c8f2b1e5406050d58706030486a8194a25343fc107512786a20f7a86ec24721b944961c38c78a247018c071809d00ee44863c0878ca23f041c09e42ad87060ab22bcc4cf0b5e15e288ec5af1a3541fe037907ea2371324277511981120ab288bd0e90f811f6e43587daa22b112429c47918fba212c3c8511381e60b4419240a9811a03cc16880a88ee3212c3b850b385f60a223bbc777105d41fe17d90b2907f223441f50718be641fc39a4881910622023cdc79b018120ae446882a8fab1f548388310a22308c41ef510f8e2616d43a750a383f60f22447c891111e428a3d0c7a111161dfa886c49d01bd442e25485e6a213091c13650d3870e28723ebc0c121a61f5a883c8890fa944162fe8538a2070f2c18a51018482190c14147cd90f61f3287fc7c10f0321ec3c050fd80ca030487381448f17222c3c540a980ae02a287dc7cb21e7222c3eb50e5a1ca1f32871c23107c11f2603390f28eeb07740d980c1013e1e4c44487888ee7205c06087750f391d963e487d10eca1dcc3be881521c543e63cb80c08ed703043c987970eca1dac3be881121c7438c03c50f790f6204287ac7d110962052879c24104f943c61f48517086143be03a8003027943b604990eb892e037a3b7c76f018143a643d87a8a1cf1ea4872c87b0f2d1dbe3b787988fcb1dcc3f250e3800e10aa3d2c8890f494386032803d01d2437e03a90b7818242dc3be50dd860e01bc1a88288a1b721ac3db47ab901a1ef23b7c76f0f5604f2862d0c50f9143660f2813ca1af22243e447b391161eca406c889101943563d990d391161e52868c3d50789433e3de82108353023c0d450cd818e0c92865c7ab10d61f3a864c13d00ea431e3d290c591121df2861c7bf2183222c3d050bf86a20f2285ec7730fa109de3e880c10ee61e6a137c26f003a09da0d6c08f035942ee120827a835b04440d650b9862203043ef90b791121e4a85ac06f060e42ce1238288a163007c019826c8787023c0d643c1878603641e050af8d7a1d6a856c72f06ea054419c836c8feb1c1420a85a50a011de63bc87f484a3094412986fe8e6f1c042b28736a15713c4854c82f0e6a1dde3bb8884a14f426c3bdc77b111d42960a8836ea1471c243a747e7911a1f9a3bdc77b10fa1cd2850c7090e69427e8348034a13b015c138509b8e2a1d3a3f7c8910fdd42662f8882b111a214284bc70509a615642d381310a05425609c8184a127132427850918e42157c845487790ee1ba2416c8831059423e38e875aa11b016c138508b8e021cda418c891106142261ef908786460c6c06f50858dda4152841c303057542062f8907f9102220c429507d8e0618ac3a18500a0f71c541d08346a0f3131c27750778a5a149408d453b87ea14ea83acc7f0cd22b1a839c3130f9241c644487dea0df1294100852d0bc51fde44487f6a0db204c835c86b0f5541a6125824d0dfd419e25480de9e7b1bcc37c85369e73126c8324f1d9e7a3c742888f38a0cb07dc2f148439112210a39ec56b0e79418e3528744a0c31c0439e505f8e021c7439d505b85fe1b4a29dc093093e119229ac53b0dea14d2301c6030e8917e62fc87448bcb024c1f7905a8bc3179406d85e0a0bb07dc300849b0bcd416e237849708c9416635290578dde41562d48744a0a7093c15d4859911a2162828c5a10e89413e3279040a09b12bc25e80dea0971d34824c87d208f22444474cf98232069a66fc6f90dea196432983090511335666a8cdf0a8633e266ac5450a8e3352822c70f0e69410e26b84d9006941061278301052140fe2d784cf0aed) (ReplayFast.packedGroup 6 0x221439a526d90fe1cd2370c85110a620ac44084f10dc21cd2935c6150c2600d2934c2070bed459618c9164845f1b1406f421f845e087c06f52678262140a932c6950e89498e18f83de931705e40e9493d927a0e1c4c5526191021cd22bdc4c90af5428e18190a2a4bf019c40a90f7217a43e4005827ca4bb022c2478856a4b7006c13652598b36164a8e8c20f23a202727c9c05901553d9e1c183ae9e8f016c1394f459e8a07947b34f459e8e3d140f68f929e8f07ac0f381ef1e8d47b607e91ec9ecf07a40f38f66a4af0a9492ac3e924a710ac928d17100e933e625281f10a4a33e42c3822f0bc5493e0fb80fd0f514936032851710f241b40a2524b80820194072924910e61e943c4524983720272923c2e9079a0ea2922c70304e5490e01f80eb054a01d2920c6170d1148fe0738469008a028291ec5a303b148ee01f842b247345c403b5237809a02aa91ac1f90222069267cc58719f148ce393875aa46302748e88210a45f0f340f09128a45b07ac1a2813ca457042c0f881c103491e4617682410f21472e34a91caa45306940d481190b194406176824107060d148805227807a01d28cac61f2329192e17f92248c8b191432586fea44b1b6c19652238b4a1c143a25221811a075a90fc295217548762d38744a4371ca43ac43f987f20fdc37f50d581120bbc86a47d781120bbc1c187d6a43318f403d9217a18a09f290ac345223e432c13d51a385aa468a909c865108215da880d101056548463618758a41f0bf407d83d5064948362d78210a4170e1c0ca513f847a44fc862827aa4130e4c0925207894a1102902c06d03fe037a901c70304dd173639385cd0eb9480603b91ffa242027a8fec6970d1d47ee3668758a3f30f441df51f78c2218aa8fac69323e71adc34651f185fe0c928c1c06d230547be36e8744a3db180411c51eb87060bbc3d8910723d2003c15951e98706079c0ca51e7865a479634f82dea3c70bf41019144a3c3080c83340158f8600528efc6d323bb185c34751db8aaa134c3fa51d987ca10a28ebc6b901bd475635688010fa5474e0848158a33307fc0369198a3a31e2c3df51c38952470a8e7c2e70c76473636b86aca0cf0c2c83351cb8c221a3a8e4c7a30f19471e30b8658a38b1a4c347503da1fe084281dd03d092a40ea8e1c757236147063d88196a37f04fc8ded0cb050546ee09f8485a0d600520e7c0f5039e121405551b9868643628dbc7010e8941ce173863b0dae41cc13e51b58a2e0512867c857219d46ce3118266a3630c2c36951af89da049a8d6c13f2262065a8d5c3ed088146a612090d704f60d0c1df51a78a1618d42205101a2021f628d2c4990881468e24380aca3431c9c3ac519f8d320b6a8c5c30b22f3129c06f516d84da093434751638d2e1d128a8c75706160f1a8a7c3cb077d44d604e91350f1945363c0807ca29307740d8803b22511ba63bc86e8a28703d424180ac8f2302743c882ae8fab022415f823f0fa945068a7807487e707343a243f187e60fc437f513b80ea44de86390d8a26b1e0403a512390aa17c2880c7cd21751fe61c3812486e343cc3fc436986d21bdc1b850f5a1ea10aa3cbc06f0f2d43c624a91348fab0b943ea427780ce09da872c06721c91dd60728774a1c3022c8a1489185ce45323b2c0690ec922360ef90e0855b0224156488b85d244da444c08b22d9220e24a916290f701a48804879891a43c243bc085224521ce0ef918a90e301c48bc486f83be4522436c1df227521ae04291508e7b1c0439e407580c601d203dc06300f501de031807680fb018c03e4195810e065213dc06704f5028604280a0855f02241574197810e065a0cdc087033510b6034842c885701a4215409d810a027222cc08b08b110a60348428886301a4218442f80d210ba0ccc087033109fe033827e8507019c141427d80ce09f2140c067050105160328144827f019409f414180ca05020a1c065028504f6032813c88af022c22b409f810a027a159c0890565116e045845a856302241584865910621da419c88310651fce44187f290b7220c42d4825911a20923b4c87b0ed120e643d88388f8f21ec3e347a390f61e8a42bc88922811d8e4448762903322244324803911220623f6c8030fd9215642b8854906b215c41a482f90ae20ba42ec87110b91db6448876c9003200443748639002218a426c801109920f6400883c90172004405484b909621b2430c84b10c121264358848907721ac41d47c390d61f0a3b3c88b0ecd201e44588068f8b222c3e246e990f21ba23b6c8730dd100563b680148ed31da400a47678ece00523b1c763002944a60748063225146761c181e705de0ea285dc06721754366083806521b1465e0ee9196a16701bc85950838122420a232c09308c902b604680ac8c5b1c0c316504f80de413a144c06f05110a460378290851b01bc146428b80de0a2a147c06f051d0aee04882baa0a7024482945038e0a140a0acc06d02b102ae04680aa815f0234057462b8e0618aa319c7030c6518be381862e8c631c0c31845098e0a1422282c7050a09140638285008a0f1c1428347398e021ce239dc7010e7533e60478cf8834f023c0d341a5811e06920d5c08f0355466e38f908aa08301bc8205199861644323eac7d5055d44a68948074a32f021c08281b10329465630e80348c07)) (q (ReplayFast.packedGroup 6 0x7940ca9131027d311e02f803497ff1cb437f4b8d85ca08fc15f82ae9713124c31c842a970f07e40888158970b07ec18183be97070bec1944b2785aa0cbe07980ac864f0cbc0648326947f0e948534a378b52029c0ec4a2f8ada181a449c893145e2a8c3368bee945f19c43358a9c91272fe4420caa10cde2fb2419c71d0e46224c419838b070e21045178b83254a28ca517c389070e0e2c1c286eb14562c845d98a278b464a42420c71d0e46224c419838507160e1c1c488410e421c7c37586f5144e2edc5d78a2b170a2c842da83a5221e225c42a92a90b4e2e345d64a2787120e1c1c5837b144e2c9c50d4a2786f60e141c5838710824a9451b8a2f144e16d41d2910f112e215451f83e107b6081c110823318ca17cc1e48a2d0a7e0c0c28285030e8616945ff4a3f863e28e43338a0890832ef49528a3c9067224c391871d10662e1c1ca8a3f10824a9452b4b878e3a1c8c449883317062ea44208b9e97070dec2b78237030e0f741f081ff05fa0f2251fc83311261c8c38e8395254a2e245264a1da3c60f82420c83306f6224c391871d10820e541c98a3f143a2c9e11483dd07c20bf41e480c703f607fc0e981d1030616a402680ac947f21041ca883306f61c7c44992a70e461c8438e92a5149216d451f83e107b6081c1cc8c65170d28fe51f831f062e294c505828f0d5209e47f28fe70952416a420c83306f61c7c44992a70e461c8438e86f5173621043a18b2714520e5c58f8c4717060f6a623ca29072e2c7c2da8399221e225c42a8b8307c2081c11082330be631941e4853f17320c0c28287f517ff0b7420d80aa97070c7c5d2866715212c9e2da822907ba0e64887889710aa2ffa420c89310660dec38f92a70e461c74375874510822c7c1cb8a2904520f741f0913303a520ce38f8893254e1c8c390871d0dd6311c419838f07220e3458f8a2917362e0c1d08b27173e16d4887889710aa21043a28bff8b4e2e345cc4b27912620cc1c6839114520e3c58f871f254e1bac2d1874510831a7c3518ba50cbe2e82419c71d1126311c5ca8833164e30f2419c39316820e54522872317fe0cc43908c390e3e4a9c38386eb0b6a20cc3a5889710aa46c43a2869f0d464aac62148338e4230e42da87070de61bac35386a918861a7c344874508a6169c2ce8c371876131c2a0903f108220cc6288864a363169c61b8b8d8a8217c2593c893172a0e4c5a08395148a1c7c95386eb0b461d1434f92ac91271c8438e8707023a2e345938ba3188e46c44498395071a291461c8c4302621aa461b92b1255e30f2958cffd0b6a20a4823874aa55f2e345938ba32362224c1c692ad98860e4c5a08395148a1bac2d187450d464aae32f8c3e912746c438e8b271746311c5c6811d0e461c8438386eb17362e0c5d28b9507421aa41c783910e9a2c7c5148893026220ac5cc8ffd098e2e7c27985a30e8a1a943518b9708062e828d8c71d164e2e8c623811d0e461c8437591b117362e0c5ca83a1071e0e4458f8a290d3e04c43a28b990b4620b45cf51b18e3a2c9c5d18c47171a047439187210e0e1bac1ca8393071a29145a08bff187204c434f8331186e1d14263859d0b4630ec61e85af1ffa1504414904710621db43a58c518c7e1462623cc47071a2ea25d1c37b172715c48304b87970e291a5c4c37b0e792c9e5c692ab06f62c9c5c3c56920c12c9e5c692ab06f60e1c1c5811d0e461c8438e8b27147a28bc5138a2d074a20b439e8a32964f2e34955837b07120e1c08e87230e421c7411483dd07c20e6417e83c901b6080c6288b27063e4abc5d18b87172620b45c44ba38e3a1c841c3838907322e8c593cb2b164e2c944168b3497470bf41cc87230e421c7438f831f23620a3c5d18bd50cce2a5a5d1d2af255a2e8a957cbe70cce2a6a956c82d17f6199c5524ba3979a2f0c5e48a950b6a2e8a955c389070e0e2c1c2811d0e461c8438e86eb16422e145158bbd175e0e940988bad105a2ecc2d192a98e8a1a7c3518bb90cbe2ed2951ca47072230da949c2070be53ff6263854109e12e8e13c86a91ff920b6263882c971b1c8c390871d0e3e2e345d14c658a8216d488785f317ef215444b4b8d870e0e2c1c2811d176e2fdc5e98a37171a0dec1148131074a0f741f08bc705fa131c1e4820318a22f94416c541221e13c4416889498a315bc2d1860697471c7c5d18395071a2944620837b25261c7c3908c5d0e3a320c08e8707045204c41ee8c510732131c2788829208e31943a752938e3e26244c6853f25462e8c6378395071a294462082290b460dec94952a78e461c745d18395071a294462092a584520dec1ee83e105fa0f240ff8571030d31963908c5d0e3a320c37a85ad0b7616d46328c6f0b2e163c915856b0c0d4a8e9528c810a8e15146288c5d212e4a8a952c53f0e4231742a08c51254a04c495152a58dea140c2d392a397460e5452852a18b3e140294fc4db0b1d4a7608581a4a53718ac20084eea533135428052978d261d1294ac0f509854a4e30383e123c60f72948c6990e894a3e07a80aca51b166426a8502a517131c944c82b09dd4a1e3818744a50b1cbc29e52838e5e0db2940c4d30a0949fe20c8508a4fb134c281527b8e5e05441b652798c221a2293bc23107b949d62cd845d0b1949ce42885f0a4e31cbc0a885590a6d41f620c907ca4df) (ReplayFast.packedGroup 6 0xa547dd53438c1e19629a0c06f00da0ed41b4533f8d0a1a1c329524783c2491a99ec2e704ed1d963b2827ca67716740ec5339847a4cde17a827ca66b185c34853338d924cc630b8652a65f11e4996c3ef08c94cae394875aa6530bac07390f8a64f161c1e153258baa0f0a991c25105114c862ba819aa29707bc17b914aa63f07940838144a63b0ff437f531b8b1214ea98cc2ed05054c5e0f58144a62b075491e810b07854c4e036806b046e0612474d31311d2097449b531384c6097c464531180de0a2c01580dea61f1af4986c7250eb14c2e26993098e5e1bfa8d2d1a508a14c1e39483b50eb94c160fa92a689d71b8c2758624a5eb07540e9805501594776307862aa30f184415a868aa15f1cbc2994eef881e107401a49f78036461a4c8c0930122477247ac905110e1fb44c88eef0e7223d485789fb0cce23e247ac8f513ee19a45014eef9322241444387ed1dde23d44fb86691726280a777c9911dde42be338866511e13bbe4c88eef215e23e2777c7ed0cce2e4c4fd4991920a221c049809113221c7c77792f511f219b48e589f2a5eb024c048866b0ce2472c4764eef8126024450188f50cde472c4f74991932224144438eef13224bd4338838711994bd63f6873925ea264290bc69905bd2646482888713221fb490b88d8a6071fb497dd0af0e71485e3388b93132d242690b8074920b241497d8908a5ff20c428d50af81a2033c04980910de61c7c38e89349f1f1c948574f7d8126023c2ce85909ef31c7c39c4f41819e3cae01582889e4b03440668093011e1bd438e85e90b2924161c489049e4708dc1f04f218d263df277ec69b0e89268e11481d4926b1a3c34886930da524c635a86de9253157429b49179e563c8c0d98ede914f165c79047ed87020dec97392ff0fda229c482c3871209229e48b8efd0056229c4948f411e8e4c0a494c38b0cd622ea48ec08d00320244015827305bd229e48e80cf00560a241eb83d1011a023c38186a30e8a24a40e88977114d24a608e8f8f0e1e4bdc97e859d1252268c49a49298e6a21fc41583871252424c4984efd910e3bbe1c3893e92ef3bf478083831ddd2476046809105ba0b643519000915f15842804887811a024418f8f788fdb0e041bd92e7129a4bfc48487ed1e4a22ba3f6d2f71e82260412c9303023a247419883410fda221c4bb88d8a6070234048808f03a2075c1eb93018e860b7297fc38925f54bf6046808f0b4e04c40eb52f7811a023c97b52fb872624724bbd0450a7e15142a3866912ee25cc4c684d325f31cac8be4f298b3e154c93e4eef811a023c7778f009e43024c04785c90b213bf60488f211dfa06cc0db8f289dfb3c8404680911db606c477e52f78b4608c40ea52ef8aae1c8484552558126023c2cc9254a5cf4bd44cb525589aa164a7a0c08d0122023c16c82df07ae3c663a181d49ddf3ddc1a28f191e8206e477751f38cda23e27bbc08d011e3ddc78f81b91de942ae0468019012200ac3a2924505bd3de634f82dc9e430234048808f1dee3de40dc8f20a03b122c92a500585be400600c802b04e53df6049809123e53cb6337866b11e93c06046808f1df73c0477d43498e1e0d22780d2e71e5a06dc7804efb9df63df249ac38712690d261a487350ef2221a264c4c909e23e46417888520890e061c090ab1f1f0e2c453c387114d254601c8077224221aa1c0d0ab005203340ac92ef25f24bdc1c0895125ee00a40668159212e42ac067808d011e0efc114895903a2075408e859d1f1e245e1c389169f1f024c04883350e1e0e1c4948935126213242a384f110521db4304868e9347151c1c3892887030e044cec22907b92546046808f0e8607540ad81d687033e4484b8091011e25644a8900107023e3a4acc08d011e168c11581d492a325642a3899d073625424acc9a3073625627c8c091011e3e44802838320394be6046808f02ca057c0e852f780520334977815921564bdc114816525e20e144d452f7805203349778159011a023c0e8815f25e24bd61c38944a15700a406681591e4a22bc97792f502be42ac9788996a1573c944578029019a4bd40ad811d02b2425c4b9894d011a023c38781d50b3a168c4be89810992151c85552f59e4a22bc046808f03a208a4979c96b071a2472978c7210e754bbe046808f02c2059c0e852ed82422472975c0cf01860ca2974c7210abe1cea792c39512393bee79281b91df54b9e0d881b31dc14b96180824f05154b8e89c92e1a18e04f296fc2fb25b14b7602c80ac84ab095412b86fea5b70224172879aa5b3091c14552d78bd2031c26152d589160fa4218916908b54b4e2ff85e8a5a303fc26152cf81f60f5c19252cd891e0fa43218430a597190c21752c985e607bc87c43f78a520fdc22052c781e60b2c05652c583f60692961c0fb258307d406f52bf81f64af60fb80dea5770be495d5153857a454a95dc2c92573092415d488f911e21f295bc43500694ac603692b0a56b48e421452b38d221a5c23252b180e214d2957c64f05214ab686d878f013d4aae0f2810703294aa6890809ca35f01248d752a781220c0c06f52a58a761a5c34551b18bca3b9a899c4ed0a951e8627687a100ed44c608b83c30baa0f02873c103020e3b4a3d0c7a1024d121e24380ad0d3e130a2fdc5fb039a08e2853c1170785319603290e698a3))) (q (q (ReplayFast.packedGroup 6 0x51261c28bbaa88f0e1c62a5445870e3112a21c38d18770e1c61d4c6b870e31aaa20cb9d070a2ec2a1fc22907bd325e1c68c96a87b063c0ea543b871a32c2a1cc4b901bd50de0a893e28e2b1c541d0874ca86b086c06f4a31871628c242fc82f10bd1976392865ca867137c01a5431882e4772a17c1f90222069aa16c40123b950ae37384f0a84f183ca1347118e221aa43a5542981fe0cb2a13c71f0ca5509611083dc999b16c42da8ccca847137c37f542180be09caa0fc5712115507600f827289eb42a427a541b8a8e13d2a0cd3cf0315505e18e82e097332e641c3838d186d2e665cc83851759223e4478734a82b09ac318541383e2037aa08c37506d14fee52293faa81f111c32b540d870e318251ccba5071628e2a05c71d0eb950260858136949b07c411c48b5872a22d2519ca33072a0e1c5264a33973e0e2c519540787320f7aa02c8b5072a2492522c38d072a0e1c522540397420e2c51a53fba7fe4feaa00c5470a822f5a9ffc391070a28a29fec37d1c414fee515838b172940f6074903ca62b168c98a4a3f8e2a28fa92bc48b24ad48c60729230a4330a7490c50d583ce43523ebc1e70fad26de24889b6a72703b49c95329810a4ca2964c06725914f7e0748210a5af126c96b5131840644c2926c1ed24993d9e1778f66a42b0bcc90a5073853641ca9c5c0fb27bd419e0469066a70304149c5404380864e02990c1e926414c2e382930a890f03d424352cb89264b2a2fdc1f70bf54b0e17e92c2a5a707dc9694c51820e3142924c04124910ab617782ac911703b444553f9891e116a9fbc48b1111220e0f7888290f70bc443d487980d221e243bc03910ed22be2cf88aea76b07f49da53a783fa4e9a9c7c041271d461e34c91869e4b1c847924b8381ee2e0a957c309255d45461019150a3db07dc8f651a381ea468a439c06510e521ae071886aa4f31a5493c532783fa4c9a0e7c055039d414e1809052a7eb190c3b253f3870e263a9f8c4a927df0c1406f53ed871a0e1c4b453eb846e181a9f4c24705114f9e2aa8500a7cb0ed499553e38aba14d29f0c2fb051d4ad6017801b04e520464088001001a4ad29efc3d704714f76123828ca7b711948e553d98df619629ebc6110d2a18b2959d2b30d154f5637e836ea7a7431c03b53d187ca10b29e7d1d303194f3607a80aea4a70afc8c94765a4a61d929e5c4a904061d5c2f3531984824c62951c05b026d29669518385071629629e4c66b0cca31da697c7170e1a1c4c69753c78e5a183c32953c581ee0cb29e1c121105944d601c9134a64f0464993506780d603bc83353c1a196050a91bc0ef246d4efe1248270a77b13542c753bb8c3600d29dccbef276f0e1c63d513581c644d2992c1fb06a604440ac90a302da0f0c26d93250e4e14ca90dc3c524360efa9dac4a10b12179a1b3c6570ca60d9c395815893970bec14549b7810e01a428681e90ee647624d8c9cb136e15144d849cb8a8e150c4e553378c864cda9c9c1b92725141e2d28506a7671bbc375853ca763070c05553af8d421c0c828477b8ef61d2a9d6c09f035e4b129d5c5fd0ae6178a9d4c6b50cad4e9e2c481a6a74b077c0768c64a7470d0c5c251d181ca47429d0c0d5018a0ca244fc8dd113e0484464526980da01ac9348184a73f11d4055539d8dea1bf41b9539b903611629ccc48b07d211629cbc1ed272b145c09f5393858a02729c8c1eb26c949be2738126906b1c3428c883524dd4e3e0dc80e5013d4e363978372a71701040db8126a71311a404f51c9808203948e4538780e201bc3958658a70b0d14436503da07a01d29c1c72b0a794e0616280a0a6ff1bf437b853ca6fb1c3439a537b8efa01d29bcc395116d4dde12082768f930bb43e4513f852a44fa9bac3bf1d794dce1c389928ab71c842ad908aa6e30914121876ca6df204c87b906b21f2002409f536d84f223da9b5c60f0c594da637c86f30a711dd60438774a6cf206c3e5536585e645629b1c9410cb70e5446146578cb61bcc32b5361a0060b0480651c9837247229afc7a502794d76384874aa6b7117434453498e4a4d2222bc3e908ad4d6609b8182a393027c8e48126a4a7004c00292528abf157c2f453578e3a1ce29aac69b0c554d4e01f807726a310249a5c8070efd4bc618f83e0929f253c46e43778e460ddc39c523b84e61a8c3a24e61853a39827b2c3e52475233e2b888cf1eca422a891d13d062540c606b80d300e201b42f4934b0bcd4086038806d09a614e24a7c9bf04f2253a7b2c0d701a61c8489148cf9eca0dec2b8903100de3fe40368f7320423b3c7b280d501a60de414e88cf068a4d3c81950318ae24084818806d00e23dac0378f591d9e18f414e919b11dd40c67b2837b00de01c481085111fea15c47678f6501aa034c1bc92f1119e0d14818934f878e4d3638e908aa5e301bc038829d1fe93b3e038806d00d63b3c73685111d9140867b2837b00da15c40388535133e0e344954f658ae24bc403680710a6a01bc81490211eca3f94288873b0e3e1c8c4e8895304f2238a9a5c4db0a714bc606b80d30e764bc4891c71d0bd1225e8918896a69301c403786bd0cb5489606a80c524493e7e14e82a51f3d243e2f1875c92030e1c4b748e991d2240412e8261121d4d1e2ce8744926725fc1c389329cb7396c14e8f3092cf0e1c4b353458532) (ReplayFast.packedGroup 6 0xb0c7de4f039e060afc1628f0a9e073c0c1608fb8966f0e841cf8b36aae33f649844c39870e30e2ab7c0c3019e0c92a8dc1a12a354c2626d9308aadb46442c8556b85f20bfc34555698c221a6c9b586b525761a2aab3c2f9057524c634d8930a19b036486655658d3618b2a6dc6fb0496536a92dc1fb07853fde017925a9d973fdc76582992029516e38490a110fa411ca2d874caac7017c315556187de00d2aafc3ef2abb125c2324b4587262d12aadcbdf070e31a2aacc00910ad555e081813eaaab03a4107551faa3e2fa21fdc3fb08c9548602b928ea01f1844a904eb99d72403c14c8fe2aaa71be42c954fb818e53eaaa8c3070515553e1b9837caa9b1c0c9a34c33990e0e6c619554b89be046aaa4c19f0b1d33ce3968fd90dfd301e6038cf2a68b221442a85f6986f31cc2da8c60955300ec03b4aa7aa822a9c55449eb93d63a349a28fb0975b2eb41c38c36aa8f2f0c1c38c4caa8b1cbca114fd986723f628a1c0592285550e100818a968b0e1c5a24eab829206124f5c9eb1d555486a90868a9fb30cec01a4eb39d663f641528ea29d670a6c14e8eb2aa830e841d28ab8aa7f0c24145504b8e12412aa9ec49b0bd11dee384877a99e731141d28c10999b16d467945bb999a16ea4f5c29f05263a624f2c9eb13ca16bc4ed4967897e037a48fc91f071a259aa9dc19d0252086c0e855398b4e410c01a812d0a05075e0ec81d704360f0aa9bc38d15b14e369e585e70bc208049c65535829a0612a23d447179554ce10d8204a14b1cbc852552daa5a315aa98c15106d1336637e836a8b77333c2dd8cd89d573f4c9a28eaaaa5f0cf41f8481180d22042a22d445071a0e145d35445a88a2eea603c3a1073e301aa96c38717994a160ab9284aa57168c8db410d821a043c37f55298d3246daa8acc430ce25452a93c1190dfd50d60fb85e8844f089ca1a552583ea0f12a89d5131fa60a7475554ed8e4653b2a91c59d0b19548630887030d321a3c251862b07de41549a3846491ab0e1c46a4989870e26224bfc97f0b6a25d282ac69920a9247e48c8385123d547e1c38c728faf09043eb551d8146075298ac21f01be028c98a551b89c6163a683c70b1a0d54661c38c84aa2f0e1c5645515870e2ae2a89c29b054a3a62a88d1070f79543e2d18744aa1b028c18e82dcaa17005c013806b00e254262118450951319bc544550788e61d12685c7090e1a342a618c7090e1e30c2a82c6610cd62fcaa81c6f50a01540606480c7078d528617e83c696af52845ab54ff8cde2b5a2b5c71f0ad553f61c98a88a9f7032c2f554f98b4e140aa7bc54519a153d684383e0a7771cac37f861927752c1e3378b06911f1c244475261898e49b244ad10f24c222525b4c5450a8e2da297fd2ff10f92a363378aa507262a32a79c6bd261e478c36f54f18cda2b62580c6610cde2c02936c70f24d951f606088490b792196198871b10c951ce5bd839317e12cd659a839328f92cd6a398b34a9df1c7ca76c3790e7152861c694a096af2d5c5dc54eb871a32d2a74c38d16af0e4c5ab43ff88660ffaa73c15f02ca074aa72c4152919538e25085e2a87312aca1c517980e245e2a70c03309c92d465a88bb087f30fe422054df8a6e14e425285e6a9bb0c2499154db8c56536602f826ca9af15c49a654d5819617a2825d04b0e69534e06e83052466178c3af54d189ba514aa67c4dd086a0ffaa66d0c1101d532e2da8710a95b52b4a64c05903ad531e777862a931705fc4c554c5848e1962a61c60f297152c639594b0a9835154a5fc309051152f6307862ea9770dd493d54b9887a5152a5bc5ad0eb952d634d936aa9671a6c31954b1887a1962a57d0810e6952b60e981d701e202b2a55c15127192ffe381860f17fd52a6198870f068d529e3348b2ea94b1c24387870b185d512e2bc85af2895528e549838f14f55286598949f871e2ee2a4ec1f503a503ce17c80f30651526e338866917e552662549064a443023c910549785e644fa861c4a90eb5049e09390c304213bf63818efca92b1a84315549386f64182a48c5af289640faa47c5b50a8a225c9ae548d8b4e04c42b38508a91708b41ef5477826251daa44c3090cb150c63509430a90f1a8482a4cf18b6233c2a42c2fb0dbd520e1318261151552062dd85b119f52d561c98b54a8ff16ec67a547d84be2a92a3dc69b23b9517e39586fe9457159c2814a1f943e28aa540c26304c22a02515d45f1455287e1c68395143d288e1ca8a22a8f30e345a74bb7909620525bac39316e92cbe5db838f165d51de11481d8a4db0cc443a926c96a30e4c5a854758dd61bb43294b258a2e3baa516cb25072e28b2a39c261151951c62da874a946b0e5c51a546f8b6a17c2a36c72f02a214daa35c72b087a14caa34c4db0a65519e38e8758943f0e4c50f4a2b94360e3c515456b8ad6422a98ec3fb263951962a1854719e9518e07f8324a8bf0e44a2f4a2187262882511c3931445518625180dea8bf0e5c590545d80ae02aa275c4eb09dd516e35386dea8b334642a08d00a8af100c83c54558e56194a531c54519b522b62a18a62914b22941ca838711592296452838b1235514e39386fea8a3024c82185010a060fbc096803499e316d467852618e124982621c3871885513e1189314a89b07ec1e2544b907e49caa24d449174d2ece5cf83851765)) (q (ReplayFast.packedGroup 6 0x4ec49980150dc20ccc28983ab0e4a262438387290a8a1cd443f851703da16b431f85b712021bd4069806d00d6008c2cc858f034a08a409887218ace06122dbc3870b6d19062d38131145518fe41585451ffa18fc1c389488c7f139c1e5807100de18fc46a82790fe23fca31fc11d00da01acacc818304f208a444f43ab8e4a0eaa2dbc9750b5e25e228ec38712e9144e09d86e10a2614744ed4513926616d42d9813a866704ec49983330a2616d42d9c3871331144e370801502760ccc28989530e5a27441ba807100de01b47b1863d1ea114761c3897e8a27276c198851306920e944bf45138fea14fc4d8928d07d704c49bc4333802a1b8439283330757274433488e286671ca439287470b5a04ec49980150e0e15142db85af0b660ccc4ae89df06624df41a4887d0fde0d2c1d584c70c7e26fa1d5c3cb05e620c428e876d07d610ac40987fd070e0eaa199c933002a151409d87070a261cd443e87ef1062147419983310696190493643338e0e151439a887d1062147419986370ed90cce39483331291144e49985af0e521c942d6807100de01b426385131eaa1c8431f894e8e4301c4036806f1eaa1ca44aa827911c918fe37586f50b3216343a2869301ae031422e84c2827704ec00a87250c7e24ea19ac335068d18fe33488c8827724cc370801512561514399892b128e16d43a5411f911e0d1497f937c802b1b844998015128224ac467871d0b6a251a00ac6e11266035c06987211746275c4f3874f027600542d685e30ea21d5408f872513f21ca44b183311386131c383806f00da01ac43a88b51ff618fc432876d10a620a47fe811d2526061245ac7070dd60354062806f002e05e40bf88b50242230c2ce83df03b21d1459382d50d3a0ca245ac4c7116a3ff243ac9c3098e01bc011801710ea26747fe8137116b20a479b863f0ed904ee370872117461d3c39489630e4a27e44eb89e713860f2c038806f00da4db47f98f5502761fc47ef487580da01ac08e8121030608a446147f180e201ac0378e9d02f205fc79a8fa30242048c306c0e9041e109e87f8076802b1c845d186e113ae00543a7872912c61c944fc89c30e0e145c08f86370662131c43a87f10695047e39289f90e524db44b140158dc21c845d189d713ce24cc3a7872912c6270c383872513f249cc19884c7113a0f2c038806f00da01ac030882b1ffa0484091811f118608a447b82791fea3a8c7ac8fa7084e04ec43a80e9041e183400a474f8dc21c845d189d71266279c50287790e97225c383807100de01b43a7874b07321a9c32b94110e611fd649989e50b6a16c44e347218dc224cc038806f00da1fd4467871d0e461c7c3908565126e16d445a89fd11f609e4acb8f56926f1bac4ed89d10b62271c2cc92990e8a106434989cf0cbe274a45ac07100de16d428b850f13fa23ec13c8ff28feb1fd4036806b0ace062432dc1310cb51fd637088f7116a275c3fa856700e201bc0358017004a114420c89f104e609847da85111f6d1fd63fa88f70dc224cc06b80d300e201bc035837512c609e44fc87250cae17a43bc86db1d651fd637a856701ae03143fa84c2916b159c038806f00da01ac00b802508a210644f8827304c239847a4489988324d523bcca050b6a275a390c9530b6a2592370c7210dc2250439093728dc31b84393872b0ef22624370872b0e4e1de439380d701a6155495885e725321064330838713051de606b80d31276156495885e72532106433089368dc31c9c39787211266157495885ad0dc2244c4a08947124a151c44783a512311b862ae89330ef2226495885ad00da01ac0c2811d1202151c37085f091334ac410385ad0e0e226411488b49133151c838477981ae1c9c069855d2562179c3bc872100da01ac0c282290cb51de6390872f12c60cc439589f90e4e281495885ad0a160f2c38386f30dd6008c00b811d026e06bc114859d11ee09e4ace8f9f06961fc43bc87e711320d04388825904c22804ab289f0ab3b567425b87452b3f1a6ca85559d93f2281406b80d500de01ac50086d30d523a927cfc9f92b3a01bc7cf866723de2802acec0e903be083c3e0878121d201dc001813eab371c9c038806d09b6566a810c5552041566e2ea853cab3301c40378fdf0a2e3f92acbc50d1ea9565634f831f0dbd564e850928ba51621faac8c69b2b1f10648ee49e78a1626c44e1854113cd5636327953ea72701049c94f6783ce3d9a7dcc6931f71419e1019066ab170e349ff404381ce010a2fdc0f10bf5492607292488b8b165c2e2551b8b3a546a666c6a319994a662cc9298a1e30bdc878476f80ca1dba8d4c2ed23514dbe032936ea1eb190c87a9336ab13077caab558780ea001413e5585863a0c5c06f46d18e4a1b443ad55838d365606a798f8e8d8703f4886422f8d8608baabfd57d0eb61d741ee83db257f0bfc95f557d87720edc06f53eb8ac64faaabdc5b12135505e0519416aaf3023c04985928d7f05541b7443f887e1afca2a557786121b7aabac6f50dee046aab9c0ef0159184e30984130c5555863d9877e8c9b193437f551f846248f2a40c72d0cb1508e26a84d90785333630a82690c5932f6a408ccd2a3d30ce6198cbc9a5f18449aa4d079a5e341a7ffc385163d17162e2929e9f731ad43454f0d8e56508a785c0932ac13c0e7818fff1e1a) (q (ReplayFast.packedGroup 6 0x1952814c4db07f50cd613c8334a037018c03280691cd1405e03180eb05ca03027fdc2471e8d3ca678e829f1e513fe62698ff58e5e054429c4ff3a8ce478c84741278206077c09349658b4e25927f4c04d2ae53f2626992709f4f01742804ef98c2e3ee2696cfa71a5a3be2350c6a10c653f0623a8055251d3eee085810f0b1d3ed626993e69f671ad49204fab81220c143614fa783723be27d1d01b0c7a3f6a7cfc2f30501336637a8cd8988332dc62083a518193e5e24993f48c970f5c3254f7b807e0f9c23493511ee7038c03a4f639ec60a8414b8fd29ec73eec14d8fb09e4f55f43ae4d579e4e36a40dc8d569e4f06dc0d88d589dff3bfc76c4f1fa38e1b4a4b9d2ed12e53bfe78f81b31e4d3be677f81b11df134b60db8f7a962f2c446968b0d162e197c5894d23961a2a8c1318a8a9717097412f8bee9623348c5888b0b0cca2c2258ecb1d1716097459d4b1d84c2097c58e4b118cc219ac5884efb874a3bea691c6690cde19c46914d2d9a5a34a43338d249a5b198c3368d2c9e573cac06f4f1d807a3c727acc2a500f91f8e01e8076842b08543e187e29eab0a3c145835704a13d2601c809c9183041c09f473d8c221a544604563840e158c0de815f0e792306ab591448e7b0f742cf84fd0c0e0804036859f09fa181c38283e105fa45148f792f71182106439e88bb0cd623122b1c44d040e158a763cec90aea3b1a79bc4a126593cd60ef860c84ab09548414f29a27a0c4278ec29f00e93c5614e863d0ec93bde288854a9d9f0fa4245842a9d6700e403b45639e52167c2b1818d0c0e061428183750402398608a815896930e1c5a44bb78fca222a5c9c089010e3bda5b3cedd1dae1f5476d4b659dc23b447698ed922023b6a5b1c033006254ba5b0c1df222e04f25afc2e506292d76028827304da2d6e351862a964f2c9c31e8fc10c4640b2593cfb30c463fa2591c24f06020a22541cd1519c2151c6924a2b893e0fd42204a058c764ce43e988630ce927f692f842b13f30034009827693cb2edc35645f58d2a17d24f0c4950d65277e03280670695276e34f82da93a7117492c49d18b2e17242c749cf86120a3a2e3c5c7092e16324dfc151031526b6075912300e91dde83c877726f9267e35e8652921b017c8c08274921726b45ae899f16ca242c4868a830cd219bc3388b6116be2d8ca3d869b08021064ac08b5b126e2d9a4d6ca83133e2d94334866f0ce22d845af8b63087a1cac307947b296a10748848658933f2c8c5c9837b28f12666142826c912b151444a49938b3a46da4c4c7270eb217544c1c4a108c921162de81970f6621124bfc697236d25e630b865492cb410c2804963892e1ae4344495d84420ecc1ec446388c616324a7c64f08a1251e02f8f0a927711d494a49378a86564a47dc5751f0123960f8808f01fa43aa471c1f10349230e0fa90d0916b018c86f489d807604140d880e9032e558403b487583da143caab486589224762416c0f900d6080c3d4482987ea4a9430b84408feb024418080de8fe3122c1f484288f4304140ee81968ef311a490042578576095c344476d8bde078c9ef475582224e9a3a7c03b0f411d2e0f2813e8dc307b48da465b87ca13b4203463f81ea125c23a80ab003e11922fac6110d1516de35b86de89a31adc34543eb8b324ef2199c20707aa52dc2f9411f81d601d2030c93300c2047c19984d1128e14fc1f5937c8b6703a4439803b27a514763c1807689a3018408f83330a7e24cc9be85b307d716d429f9080823f047c46783aba6e6250208fc061126615c43bc4061823e035c06985e9126601c4037806d07d60184384851d214221f482384d10b6a443c81b8ff91ee63c741d582f30a2a18f408181eb027a4dc48de44d1823e24ac036806b09a115e6409906b027d14760308933023e01b40358545125613460c28485871a0e544cf8229116d018649983eb023e035c06985e900da01ac03084850b6a15044678ecf138625040c2928d040e27842fa8851107e15e4268948d118606444c944d18bea21444128401082a26b42368393072a21da242c015090901861f5811f01ae034c2f4801500c2121684589d680c324cc038806f00da01ac03085b50e26233c76790371ff23dcc78e889d007614540818185040e13444e1928d13c217cc428884f107e411c9b8903f0af2443c1f48485223d134628a87130b6a17cc428884f1056411c9b89079221e0f94242922c87d7047c00a806d00d6061410383eb211628121f5c9db126615149a2937c823f047c2d98946823f047406b80d30bd224cc037806d0046005c012811f026e06bc19985b51d9e233c4f38ff91ee640a40b88fab01d20fac1d582f3270a44fc80b8fc904da0af416888771e290fae2da888f105a270a08fc11f07d624aa08fc4d10fea035c06985e90a3a047c467865a823f14741ca8713126615140378ff900da3dcc03890370a2a047c28e80d3004604c40d38f9703ca041c86c87a70f66482a28ec8cf126625042a2851d0262228a28ec92d01a6008c0d781a71f2e064448c44d181ae034c2f484d50b32163c06980230b6e0692199c51d1255005600a891e8277040c268851a802b0ccc09d86e1002a24cc2a286f50a7e26c49bc85b78b4e499a1d5c06f00da3fe41a28f7286670ccc49983ab0029144e1c3839511550eae38394ae8667) (ReplayFast.packedGroup 6 0x39cc0838575263e39a41d285c29ceb18d443c90f7092207ac03480d1019e020c04782ef1d1243e40738e751e82195c36d8f1e9ccf18d4049808f1d7e39dc7488e671d123b0a748c71f1d223a9e2fe908a9d23034406690910bd13a260f281070a2e15e443c4e6f803200ac1398091011e0e7c4d2892311b609847374e79928a27cc00c80910056023c4cb88f904e609847478e6f9cde0e0c7444e539ca627ca734c091011e39cc7328ea910f245bc9904e53a3e6280a463c7250c2e44220c8ce69118e3ad40c889af8e8626420c8ce9103221c9499887571ca506467488eaf2af2278c0478e7901223a9c4d7899703220e0c75e4eaf819e033437a86f9266219647298757217d3a7606780cd217d064606780cd132e0f140c892f711893a460478e79012654ba729c08f1cf202447538ebd0706265a463c71f0e72023406780c3003202440158e9d06ee09cc74888c723ce0b62463c08d1ca6024475382c32ade231c1508eae9d3b18d43f680cf00560a2474e801928f2024475382971d8e43ec3e44ec781223a9c120808f1cf2023472980cf019a0b0c15693749cd352dc76292fb1d8e198c06780cd005200ac1458e9d21220de40ac88d31cd20d1475e857117464d3a763c0cf003200aca4488ec9d8b27cc33188f8935f281c4f980d1019a024c0168019011e27a476391910bce166c92a89af084627142018ec49d8f023c73c80931d923b1c2da89e313b2136c2ca552f8b223b1c4f154b791e2033c00c802b29130a2c74e829728f309cc748543b806600c419e5415845204c451b52878d464a1aa08c0910126472aa06c6a3084250529fac5d523414bb638192eca7cf1cfc048808d05ba24129dec88712094de6a828beb0cca2fb29b8c10303da04fa9b6c2472b1910e621c8538a6a3162483253458e824e2c07d92210dd61bc438092c307ae457caa7427f847a0a5413f52ff99ca098457552ed85a209ba95fc2ff22894a560748076a5271c0c3828ae119a209845e05273901a20da8bac7030e0a336c5718261178545c64f2842ea20345c43f84d258462181a0abc6eb0dde175c0ab853699d308f4670c2e704f932068b8807a985717b4261447988f2108a613c451184703d42418f9298431c0c3808bef024229c260acbcf071a3272589c7410446173c3034a018e82088c101860693e3177490849bd8a7e1c0438280df137a275e4d889d693db1bb439f809101261a3a4e1c7030e021c144b349bd89d212c406f496799ca33b432f8cea91ef1c0c3808705182a30b461185470cd6308425d8c2a91bb1c0c38288dd11c319943358ce091bb1c0c382885b99c6198467448278dd61bbc21c849b0a6513a637586ef00da01c429c446d8a7e1c04382846d09da2374274446d8e061c04236860b104e2bdc57885470cd62bbc25d8af4904f18dc380940d17ad18de38185470ce219bc67a84bb19fd182e380870509d349cc66b446d8a7e2374274846d0a8e182c46e87030e0218dc0908893153a23843308a9e8c6f1c0c508866b0cc228544708a128c17047437586ef0c1614e4036811d0e82488438187010c6e2c5c25d8b0115fd182e3a087030c1608ac303852d1379182e57f843d160111b6274853f11ba04743a087030e022a8c5868121142e270c58b8b130c1627b4258846d012a0764114953688db1c0447b8703161a23e4551873f12ce12dc56f846d104e216c312825904c62a2c8b286df060a0b6a4e1c7010a7e23745518121142e23dc47c8637823a1d0437686eb0dde10f429c85330ca6270c32c44e98a7e18dc27448e18dd61bb421e86530dde14cc25485390402196436084bf11c118de46e86630cde19b408e87410e061bb437587010dde18dc5008b171126280c21e81210a7214cc329865914ee270e0a7849b22e918de3818705096212fc25b950b0c6e270a4f6c6eb0dde053c10d89bd0a71270e38089bb97ea0e1c64046378dda1bac377843d0a72194c32c8151029e18da374c6c10dbd18de3608f2a89d314fc46e84e9023a1d0438186ed0dd61c0437789bb17de27c44f9812114e2270c29c8533027208040a886370ca61964254830911c203d411381d88c6f1c043818bef184e0cc439f8b171a4a480413c87191bea0d2c31b86e893871c04381853f0e7e1bbc21e8b171a4a270ca369201184e09e42218df293871c043818bef0a5a26f4114943a937b11240c249bb8a7e23742a386690ce226ec21e89c293771bbc375853f0a6614e410087030dda26ec24d89bd2202270e38187010e0a2a0c25d8b16937b01b438186ed0dd6238406f865913d926ee25f84bd1a2d238603681511e55237638186ed0dd61c0438286ef11ba23844de8ce5137619a43388ce125264a5467148e18dda1bac38087050dde198c337866d19d6270c4e292bf19d9237638186ed0dd61c0438286ef11ba2b944708aeb0cd619845748ae7257f10f494ac5390ca614cc10084a90d82259a949c7030e0a10f467052738e061c14668866f15c1196e024865aa4e31d0437780d124db55e42f152678a22143c71d521d8e5a0dca905c6170d153fce34986b71fe61b7a900c9cf27c21b7a8dec6170d8e1a2a8dbc10b274d46d605182e0a23f1c1490e5117860e4c8a884c6c70ca54406a448652a1d71a8c31650d189524afa838c7270bbe1d7281bc4a909424902816c7250d8e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2410c0930122471240fc81f0a86151c4e6481f936615144dc47bb8df21bd44cf44f1898e150c278467988323ed20ccc59f0ac249fa0c8c08d01224792016c02d11da19c44f7402d9e5a00860cc85670cf21d0c92a8191004203440668093005a02443dd89910d1e179c2208fc907023cf233cc679128a02340478395071a23144d189a8833306643ddc67928223c844f98a030cbe27ec363855e8333064433c802101a20334049808f033246442f3859d10410666068802d0f76207c0cc86f30c2e110449481510701066606880c3012602440cc8fb923fa130a40fc02d00521be4272843d03311eee0498091011e1dcc2ca87430df21a3a3b9c0d1019a024c047956c8cf30084068802d0cf24244220471f853a0a9479846798e3e507a2adc08d00520064047813702e207520c8c02101a200b40c8855b0ad611022b4c699132106460c892f71041157e049809126690dc637b86fb0ca5025e01c86791ee6218c3c34083a3be1a32010c09725ce53b445d802111b60e344664021a5f622ec14e8083269a033c06683bf004203440618f2b011a023c2b4817902fe07441b8958b11610dc6046808f103e3c047bb8eff070625ca041c0831c9a0dc406680d10126023c3b985930b2e157c84547739c9a0dc406880cd09b63a9c2f4408381060dc4a0f40839176008406680d10186033c795829d117e0f1c0498091011e020c7bf8fcf1f9a15d44be89a10736255a041c8bb0042033406880c3019e3cac14e88bf0702023c1e38f4500c6024c04680830f763e1c7c28ef51e863e0c24680e30a2e0bbc3b987f08f770e0445d80cf019a0f1c14e802101a2030c79580930f763fb47a98feb0aea145c84889c8917f033c06683c70122023c7e88ff10f763e2a45dc3772605211e14e82a505463eba410c8c5072a251240fc08d0122023c7bf8f05036606dc7ce81711e5d025ea0880968af311345ae4191928a0e344d44099a6c23c3a04bc097032215e404c47ed8dee4f622bcc0d1019e033401080c3005200640158f2b2122507c2b88ba302b21c7c38e9061078e05d40bd857904e611343f68663164e23fcaa088d28fdb023404781d1117e27fc4c68efb12bd15e6046808f03a2256c45d8977130d158e76b86231dc50dc6049808f0dea0dc479245498bd20dc62cb8592832353b404cc9f3012223e4331866d13f63be450140978a92026404b81910af23b1431c863d0e8e0d0c067808d00320244015808f26ae0a2c1398e871d2a39c47278ea5047e0b0c2b18e9b1ece0dc415645638e8e0d4c3ab8e630ac63a8a2bcc9fb131a0ddc41045498132025c06780cd0a9227ec4ff898d06ee0f144d3839f019e0064015828b11e209cc74d82971d1d152604c8097032218f42a4866311f2033c066802b06ee0f1414588ff11b239bc74d4549819e033401589f313ea261c1bb83c5134a0e7c1458e9a8133025c0c885490af2026431e89fb0c7a1ce43f6881e90430e144d3481f934e0e144c64099819e00ac14880d1019a02440478e951ce2026436983c91d364ef43ddc38312d625341d0899a8133033c015829101263a7c245808d1c9e023c73880911d2a01a40668ea50c7227ec34686990d2e422c48889ab07921eec04d809921aa3a6a2bcc0cf00560a4404980910e8e15e440f8e951d3e3a9424583e90c720bc4359886721ee10aa2bcc579103f18f4a6b89fa8f77023c7388105020e39640b08e628af3033c01582910af20e047314579819e00ac14880931d3e0fa4245808f1ce2024474a874701a2033408381e50ac63a8c3ab8e9b070615e428585111d4217f42f1857303361eec411845a8af3023c73881e5020e024c74f85790fe1158e0478e7103ca024c74f83e90916145c2ba85c3108e43dc2144549819e00ac14880cd0052152438e872713f605644ec863d0c72398c75285170ea23a8a2a4c6f3033303440678093012224d204bc0cf019a231c04b81990e5a0f220ccc8c70332471c04b8e9d0a91066630b8659012e231c74e8739118e158c0cc8a0713c612ec4f485b11d75158e04b8399118e024c04792550ac6207c2ca8f7d0dea1be426d86591d3a1ce450389d913d2271446293c31289207e46380970ac603440668093011e26bc8c845638126023c2cb85930dea1be432c8e9d0976152639c8e528333066446380d1019a179c2f5872b0a9217f425a88208a93134c2a985388333025c463819101a2033c066808d0332142c2938521103e179c2f689af096a2084273850124fa057c82e85491caa3a0c2b183c48a93024c2a48837101a1fc475b487983660842410c02d0032542240fc093005a0064047925524b254220ccc0d1019a024c014808f02b217a42f583610b2e554ca404097918e06440348093011a020c048808f1cf253bc1c08e671d223d1443c8e5f1c9639947368e6b0aea12441f4845b05de15d41c18821103e208c3ee90db0f3a4c840cc8097001e0ab2726c0d1019a179c2ad85ea90f353bc7bc83811cce07ac31a8069012602340418091011e21e47668e571cfa3aa4245838305de393440790f70f6643e495580e5036e3a140b88e5c9c9b024c7678ecc90f31c7c31a84910a2e21e4217808f012639ec083881320d64e5a43cc635011a023c43c880f0f6639a473a8e4d0706041c9904e6990f2204c424906b0a2e12440f58091011e) (ReplayFast.packedGroup 6 0x23ba4bbc09102e605c40ad8a6303ea25dc0d7822b10ee35ac4bc84b1137925de3828137002e25da531c6eb0de20db45918d991ac2386c6f780e3068a525a4bbc1f513ea4a9a4b9c0630ce61bac1908319063e0af44b98d530db6021407188771d66362c0d7877d14c635cc8f687591b1212544bb8d7103d2215c17b88c31afd298e0d78085036635c49628d7f03c20bdc42b925d092a36149d38d8892e701cc3a0870106420c7c15e8a6306fa2c9c0ec8cc72a6a1d040ec8cc70db6256c37686eb0d3e111c329896b12e607ec6ab82a31336284a663c69f12b6096416f8705064212c48b382a3113d2c9e18f870106fa05fc0b28b27198d333e288846c998f1c0c38284bb096e12c4a859344964f1b6c3a086ed0dd61bbc34f81f703e207d42c7897312d61a2432984b70a75298e6b08877035e06e40db8dc71b6625de0f8897693df017c211495181c625424adc95b0592298a4adcadd12b6018c1908319063e1a7c15e82df1ab6024404280e3007201dc4a888770efa06bc36d89ef23da37a46ef8de708d212546f18497230636440f6885705ee0bd46ee8dd503ea01bc9534af380aa04da23cc0590e061c1423c4add8596298e376869f0db61a2a4adc319063e256c07480e31b7e444c6ac49ff80ba04da23cc3ef08f127ce31e8dd492b71bb434f86db12b627fc6df495b93de1b6c37686eb06320c7c34f82bd13e61954329806f09321fdc223895b1bbe444c12392451aca016c43b81b91b01256e376895b007e01cc531824720fe491402d953494c7076c03782bd1bca0b7c6ad8b2300ee21dc1a1877d03661e946d5814d230a36446f3850f0285281e863913893e71b6c376869f13e6280e972868a93e71b6c34f86ed13de27cc4ffc2c90d1527ee54f8387158927ce38187051bd237546ef863b053a2c2457384b708062b724f7c6db0e061bb43758319096e110c32989ef051650846f48de11baa0bd414e8f9693df1c0c382801d2301272617a829d0f251fde38183210d3e45948b3808d200919ce381870106420c7c00d8101256a19cc3fb8109021627241be817102520d0c4f78d911b5636fc0f290d901d241ac3c18eb325c6356c6ef8483015527be381870513e619cc01e831f0e0227241be83430fee04a40b8810b0212006c19089ff13f60a8c4f749ff81d2038c6ac84b7015527ee38086730e061c144fd84bb0546188c5728b0d0a8e2bfa4fdc31f0e0227241be83430fee05e408581090ce636ec6d191370fc527be6db913b1b3927264f789c893eb12cc11c49ef81b61fdc084810b1b661c0c95a8ddb0ce600bc18c89cd040627bc71149f3896e27da4f7c673004600a418c802f0fee042438192b51bb6042c6d989cd2586371c0748d9903ca040401887e30efa1e0c3d289e3272e04fc0d98e1f0a16358422082cb1df1278e0f2906b21b61f0c09f920d032d27366cc86eb0de20db470d82891bde0a5411e92148fef19cc0398703256a040437887010dde0c7c4e481db028e046c0f8818306fa0d0c3fb8d751b2236fc01d813d136703a49e947f7863200bc4e486f10dde051c08d81fb0dd60c7c380867300e607c40c1837d06e60a2c31a834303fa040401e86db0fee1df44d947f783b61fdc3d28819027a369c6cd90f11b4927260118029096245924dcc13d20d61e0c4d9c2a300f526be1a180bb016607ac89f8e2b06a237da4d5c70127f926a60f88184934f25e4236497d9b2214446f049798e021c144bc897d0a8215145e5497d92f21c044be917492f31c0c380897922ea150c68c8261160925e638187010e0a15042a292fe8ce70c84339831912f126965728b0d1347150c57849a18a2214346d246378e021c146678aef0c6e33ea4cfcd9f1c72360c933846c92f31c0c95a8023005200bc37686eb0dde1b6c224844d097612c425b844f0ca6037c14581470a7225e46ce8e2f1bbe38c46f9899b0a220a5c57949798dd61bbc29c86ed0ca61c0c95a87010e0a25e46c88de51bc2266c2888a830c16100c66349798dda1bac329862312f2266e4cd863b0c7a38f24cdcdfb0c7237d24bcc7030e021c145848a83052e37da339c31f0642006c38192b5020200c4017870506321b5469d898d0686052469a86db1aa225e469c81df027a1eb485e8861097612dc2118d470c4619cc1458d3d0c760a5c99c46738e061bb437587050c6a194c3398447087a3534a328a63252525e64c68149004600a437586f109624b0c113836d02e225e24c6c70106fa350a4c3c1791a8525f62a18be892f31bc4377897703e607c408d4977897608e24b9c6eb0de205341b9496ba5ca4b7c16f495f892a22324adc2cb0d15255e17886ae929b1ad44bc493598ca4dbc491c01108512446488829d052e3a32488cfb105463a6247fd3e116463be247cc2230c0d15fe2bf8e510536393a2bfc29d054a3c1a0d4c1fd0afe06a2478d4db04dd234e4698f9b053a39fa469c2a3052e3a02467c5e70ee6037a38fce5b0e3e0a6c72c484791a6211c46788d3108e3a2a46dca9315022b4a469c2a105460a5c74b48cf85363a1a466c6932ad61aec36f48c5820e1e343c4878f21d21ec43e190d9228e065245fc4770afa3cda45dd34d1e421adc7f994670b5a17f4467402180424bcc0108385070e248a010d3bd004122c6269945e90c7110c315402d8d3e2472010c0212822)) (q (ReplayFast.packedGroup 6 0x96610d86ed0dd61a7c12c86db0f2225ac22486528f2305d42268d811b0e0c7c380837d06aa1c0c37586ef05a235d422484bb12f2188c29c860b28ca340212cc1750e020c7c10d837d06a20d5415e855b1b460964715887305960b443d38e071bca43cc11f82ef055d156e18f870106fa0d5437686eb08da1b6c224865325be12ec4d3897c84cf1c0c8bf421b8176086c69e82671bee37bc0ba81691aee364c2368511089237d2133c1811bdd086e10d8267096701b418f80bb131a053444f4267843605740b48d7d040e086c18f816b096605a418c82671c4112ce03687410c0e12cc10087f684cf0af44d38ddb22260b246b08dff01ca06e4020879084370af456e82670436156c0c08d99249605dc0c08d7c8ab706046b0421b84ce2b7418f82bd0436156a3dbc1df0a22050a2adc6eb0de226ac12c827f82ea0dba10dc267089a1b6c375821b00d62b74378831909621fdc066855b04fe0dcc41681fb133e26843db846d01ca354a3dbc9a108da362c6c08d891ae20bd44db427f8dd61bb432c827e8ab71bac37686590de205d41b7827f933623da133c21b15ba02ec37586f1063e0af44c68d351a9234c41b781df249634cc0bc8d4d0a22050c3d788170db64b2c6a8421b95ba02ec3a086eb0de21c043828319063e0af410d837d06e6112469a8d31249634cc2ad81791a9a01c437686eb0dde1b6c43891e30caa3544500946d1a9e18ec28782658bde33da12ccd6b1b46492c6c3421b81761bac378831f06de11244c640bb8f6e03a410d831f0e020df4132835306a20d0c12c82cb12b600f433982bd0fc61df43bf87a521ae1f14461913f04fe02ec17a82950c6a08f485d82671b2a18f40a186231c1638142858e03094e46aa461c7051b2621cc86c8d771b5a071457947b784360c7c380837d04ca0d443db834304b20b2c4ad803d1b86370414a90bb21ae1df403d42658f6e0c7c380821b06fa0d0c4ad803d118605b40bc82651b9235cc6c781eb020626e2132c97304361c0418f88c302da09946cd82ef03c203a44ad823f01121bc4375837d06e601bc12c803d057a1f8c151877d0efe22d488387c509120ab413387f71b1a188c0fe8d9d1b4a11e42468da084cb03a44ad8973047e086c4618179007a0af44bb8d7f05de1f8c151877d0efe441c3e29119070e09924bbc0e912b60c7c380821b06fa0d0c01e93d310e525ce18f870104360df4461816d02f21edc1a182590596256c01e8d951af2370c4d9887291871edc18f870104360df41a182590596256c01e80730ce61c144618977030a2bcc0e289af054625ca4d7c25900e61c0418f821b0f6e256c165837d118625dc0c287050ce62bcc0e28343057a08fc4de80e9135d26f66e48d8f12ae36a24d7c25900e61c0418f821b0f6e256c165837d118625dc0c287050ce62bcc0e28343007a26bc6cd8db5054644ea4d7c95b047e09640398701063e086c3db81850e0a19cc57981c506fa0d0c15e89af1b4636ec4abc95721b126be4ad823f04b201cc3db81850e0a19cc57981c5007a0af44d78d8d055a1f643c08076935f078412c80730f6e0614382867315e606bc4ad803d135e0a8c81e49af83c2256c18f870104360df41a1803d0bda25e49e9814292ef0d0c0af83551ae635e46bf8d7701d20bbc89f48c38f6e0c7c380821b06fa01cc08e81852a6a01b444fc4b10fed1ede18f870104360df412c82cb011a256c33986eb0de20c8418c82bd02e205943db8223045625dc44f83730966457a44fc6eb0e0a230c151889f2586174490849779af235bc4bb88e31ae125de11f834321b21e9c3d690f3217a0ab44d747b784361c0418f816502fe05c41be834304b20b2c4ad8321057a1edc6c38d791ade25e411f8977035e070c6b890d918a21eb41c190bd135f35fc1a8921f1aed25de9c58a4d03b607d46b881431afe255e3d390f305591ede10d8701063e05940bf837d06860964165895b06420af44d38e071b4608fc08189af027a1e9c87987b7271629340fa8dbb055a38aa3dbc2cb1c0e1bb418c869f057a070c6dd82ad1c561344461421b8e0a19cc12c8977137a0b2c046895b06420c6418f82bd1bfe08fc6be89cd035e070c115821b1b66269c0828e2102ce255c70d82ad0f6e47a24abcd991b6637fc37586f10daa0efc1e2834306de1d1c86c806f22be1eb411784891096255c71249cd92ee0964046832106320c7c4e6918303e627d24e6c7050ce609644bb89bd12b601cc1908319063e06243028239149a07d46d984b7139a007405549bd83922bca4bbc95b0546371c074895b04b20b2c6ff823f007a0c8415e80750efe1f141338265137a25dc0d78a63038a36cc0ee838d2251298e19f8d7c937b188c2418e1c92ef3e4c3118e1c92e736bc6ca8dc301d244ea12cc69f12b6096416f86730e0a0c8418c831f057a25cc4bb89bd026e005c02e8a6301c621dc759877d164e4b1468c81b3198e372a68cccc71b6d2c9e07180630db62c9c663c7030546188c569cad3071a2a72593c0851c4e38d46e581e105ee06cc42b8db7092a46147194a638e063594151862315a60e4450849bd807a1d0438081af03aa21dc6ac86db01d201dc151877d0f061e943e189bd1ac607841088d610bda0df40bc815f068635ac6aa8979028526f66b680910dda1bac0fd88712436194c6b391850c72) (q (ReplayFast.packedGroup 6 0x39ae76e8eed01fe12748af4e6996463b6a733ced11682462407b82fb16823b541a1837503020cb4774844d08921b6c7718ee51dda0f943db906d1711399607d91829cc70f9c22c4e5f868a42ec3e988170a224f42502ced70ac6281272ec0210c7a18ec772918b1dd9396e31a83011db6022417d8edd06123bb403282e325b6215c42587bd1cb61b5c3584e5b81ba03643a387491dd617a42f686011daa39661e68216850707ac03283451cae43e487e87cd001e0a0a72bc009001646fa72ac2e305f60bf476c8ee104820d14729c28321964c7a728ceed092610f47724e4d83be078476883611dc1392e72580f91c91392e070803d054601d43be910701fe2e3476e4e0b87a24542702c2e5057e453c7944ccf8a16145c6674a0381d6280a701c0e101f20d6e7ac8e4883534c9c6a9824f20a61a641ad92af208249043a2931b0b5206a21adcd5306b537fe8fc8ede86b74b94396835b0c921bfa6d7c011002604fc865827c9b5b204c40a906b217a04fc007827c9b5301ac07b80de9b4f06bc0d24d9183c20ba442b4d7181120bbc87c4ad186f235945688d6d82ca3b7a6b2c16d1dbd0de60b583789ab343141404d5785ce0bb476e916b1db5355624e87570bfa17a21bcc16306f23b842248ee509262b741858eec95a306341a98ee106f33b540a8814d00da3ba46aa80c3019203fc07c8edd1c9206341e6835506ea0de476c829915b22b342a2904d15a135560a8814d00da0d0c05b84891aa626ac724818d06aa0d641a78ed91aaa3b941fc863508863b8c89c829d0efa435c7cf4d55816e02fc244848b09263b9c776809301be0c1417f8edb1dba090414c827b1aa3431403e4d3f9dbe0d5476c4c4787e2311a696c06f1aa63c7403a8ed7006e091c01f803507e23b8a68ccedf19fb0d547684ccf82b23b42663c24f048e0b6407b82fb23cd320e76d8ed71dba0b6415f82a115092c968f08b2495bb124456e8eea988347642268ee298670d5476f4c2f80f60a741518ed918174fa476b4c0787f23b92602c3511dbd300e86c8ed2972b019c3ce82771046004c22d4b5981124dda5a6c28121ca435c000937a968305ec76f4b3f8dae0bd4249864305362ce443386ac9673190c24990f70f9a10ac0099336966f060476f4b278042478256ec48b1dce024c4164a638dae18ec14d802105ce473c35584950e8e3bac1018add000a090476d8303105a3924531807505021e141a187e522060f1a56ec6d70c760a6c173907304fa1f343f0838f0629272631d89c912130004005890894c7435c501c77d1eb127d605981eb1da2058c4e6c07d1c9126f68ac8ed0936f3b7c4d7c9af03b607740f181e11da63bac7708b870a4e14bc6a989b7222e3b624dbcb870a5a4c9476d8ee502d2392428589b71dda0c2c4dcc757079126de4db92cb000e48e24dbc4930c86090404482f500da019c6a990f508560a6414a881521ee205c76e8ed7217a1e1c43d8343136643e40b28f6500ee3b54771803703ba078c0f08ed31dd63b840478111170e14bc29383d120d244c41f88034936703a44d7c1651da926ae0b48ede934f190c1f28493086108568c983cd03c208524cdc2d1228525f605181d892ef126c90849738c6e0e241c78b94922f34b448b496b9882320c1cd8c2e92b730a4659839b18f9255e4ab8c0b074a30fa4abc3a1073e300a47bcc4107420e7c60248c391862ce45a083a516b1230e59b8b3f07362d32295c5250a56094244fc64f139d21ce6038c3284b34114614415784b2193c1848a2b0d020fd4066806f2b1a0a3c00e8447096e14ec0ab95708fef35041e68d448f8b14c437f47918e5e14da339c59d2a9118de1c68393070e2d0212cc69304b1156e1c182b284b35634129868e843700cc1299565084502ee05d821b04b234e42ad817102fe05946998d4d1a6a11b4288850f1a92353c03886368ab702ec6a1825984361c0418f855b06fa371c12c817d1355096618f87010ab60df410d8dc702c6366412c8d7d00d611b4288850f1c3e388c31bc1f70c6d156e12c806b04361bac378867302f606040b48d731ba2363c2ad846d0a22143c1b98dcd1ba6080c31b46738436371c339817d1c4119ce12c8d7d0436371c035846d02c6086c6e386eb0de236641b685110a1e07d470f8e230c6f12943fb460b9bca36446f08ccf1ae9096610d817502de371a10dc0bb063e086c1a1898d04b205740bb89ab0e020df46cc87030dda1bac37786db0892389470f865319f9096618f80bb04360d0c4c6870106fa0af46be82591ac249243c690f70db611347128e1d0892387c259c3e51711096618f870104360d0c1be8d7d017626341688ddb0976269c22789aa8437096410d80bb0dda1bac18c86db0966111c329828f02d60d546a144b384b2111c36d8259043602ec37686eb0de20c6434f865325be25ac972828b051e08ec30584b306d9182e0c081791a6a352480d8d3b1a7e34cc0238089020621cc3d3876707ca0fa46a384791a9512ce1a8844f1a85096610d86ed0dd61a7c12c84b30db611243298a028967081c259818a84b3086c10380bb0ce61c0c380831f06fa0d541a882591a6a06146a28ffb1a76182c38282bd05962bcc69f81c5047e255c69b460b81761b6c69d8d4d0e061bb437587010d3e25ac329843d0976110c4bc8d470c1618dc31185471a01) (ReplayFast.packedGroup 6 0x392455680e904a215e40a18af5a0d61e0c03e464b84a63a94325856b966e15aa325c64b1da2081c12881848c97091c1278edb04a6031c76a81f103ea3b4c7708edf0706192c76d8ed71dba0b6415f8a7e955b3b540fa8ee103ee3bac0f88ed304a60364556828b05123a9431a83431dda436424a82f70f5a3a2c3ff884b01d63a22556ced503ea3b840f88ed304a6036c06c80d3019a093c76d8383044e0884505839115710946724825301d22ab47768ea5048e3b5c01e80750efa1e9412881db03f62c94873813e955b3924074825303b63a3c4af8aad0002000c01e876f1dae0bac1788edd25763b6a556c25312be03a40ed8aad00ea00249704aad80c6094c0ed80e912be44ec86f8ed305ee07ec77045799dd2143c7548eea8ad711245a081871dd23b440da83431daa3b9428887b70f4e1eb43d787b30ffe205c2b58eeb092231022b5c1b506ae0d441a18b411daa094c0fe90e70ad6093c9728ea5266115ae0fe8ed31dc23b6c1c1919d23d22af410685cf158106d65a08ed504a62c8c76d856b040607f47708ed303a20e0c0da8a0a8ad7094c59180d908923b942bc8ed1051e4fa476f81811dd214445a08ed51dd64f8c2f78aad15de257c2b584bb1dda11345b38af715ea52f43358c828af33b6c0ff81f90402053c0b58ee11da63bac77483830a1a2af2129c2531da226ac753425384a615e475342539d4e112406c82891d4e091c76b825305423b745b3c0d905122c8c12386db242e2e0a129cee501b20a240638ea7048e094c147863503b63bb473f84931dc2194ca2a87251dbe06047748511085e204c835844d027e158ca5e90e716ce340a2bcccc7050a04e47338edd05423b5c02882730c1e15e2663c0c701b24b64145828f1dae0a8476f8edd06ea331c1924ea79c92031c06c82a3054a3b5c76f8edd27d24b641aa83511da2094476a83d7259e0cb41648ef89d4b56347728ea71d493aa6100820303ee3b441288ed49d4f0364144814d1da23a9c28b8eeb040607dc76a8b3704a13a9e06c8289029a3b441a1828b0c6a076c0a187af20d6205c3c18b371c9201ec003842c9d4b0364145958d1dca0a241a1863503b63ba40a68ed10a22050c3d7906b102e1e0c21693d1000e3b8c03d844d1c913a8e28688650b823a7642488129d1f124c2238ee49d1343c476e4e878a2e10ba5b3c7491d11257e3538343018e03641448b23051e091c76d8ed701120bc45b3895f1cfe39225b3c34301b20a241238ed704a60a3c3538edf04a211240c08ee51dd214442268ee3297a51543118af0939f003476d84310c6a4b92128ce4901d23b840ed80d901a603346a982511dda2d9c4e782a31dae3b7c12393e925be3a3c1ab834d068618d43238ee50dfe3a1c77581fd1da6439c86c92e30f5e41ac77188170f06311c03b84e3000e10ac24591b0939f2d9c1288eed1c9203a477081db01b2018c74e834320fe3b5c01e89cf05122c8c03a864f04763b6c3be87811dca0bbc6b8910709223bac0fe855b1da53a7672480e903b63a7476b803d227601d4769877d03fa1e9477581430a2e143c7728e9f888e3ba274ec2511dda39240748ee11d1e3b94743807d1dd61df40fe8e978f4a300a5b3c2511dda39240748ee103b6036c06c8edd05d20f3415288fd06860eb487787470ffe1f949239193062a0af436a90530da63b6c32783831dca2d9c7698e871d1307f477548fd9c920a9477083cd05d203a49f48ed7007a3ca415f8edb209e410477286350d0a407477342519c9203a477081db01b23a241288ed303fa3bac3a488fd1dba1b5c15283ad11160d0c3f093e90f023c7476b48fd9c9203a41288ed303fa3bac24a8e891dc2076c06c80d3019a018c6a988fd05463b5c76f824727d23a1c96f834306ae0d3477286490dfe04646238ee322724b8caac877c91fb3bac24a88fd068641fc76b888d911a3a5659180891db523f67708eeb0e92125435380e903b643bc3ff884b21e218d43af92df11fa223476b43ad81d20f34152918d07593a3e06c864f25b13a1e07481db018e036428b849110220bdc17482ef1dda3b7476d86db1d030b2419442519d12076c724808704a23b9431c84930ed63a2c15182471dad09461038139031e08140438e8901b61a9c7248d531d0e00cc1298247049e14ac76b8441054619444468251091e3a047734e87820e03647248e8f1d0d3a4636b83149d1f076c06c8e4927d20d0c9718e8d88863b8a745c107010e076c06c87969d13036472480b505e20bdc1758edb1dc23b7412781ff03f63b4476992bb1d0f3b5c01e82a3227639761a18288900301c401080df254e0b8c18382fd1db63b6476e82411cba09f43e98801239d3a1631c8c81085d257e0fa82031daa257c7754e7f9cfe3a0e2248ee49cff093c76d8eed05e20a14183861b005e00ac31a8425092639fc2178e831da207fc1b34e83902641ac5a08ed5060e04e40ef936f027e03b48738edd03f6457c258844f28520f440c34e7f805e142c7388ed11cfe145c1018eea9d0316149594e7f9da2145c775802b004a1ea273ecb371c912c961278edb048e3b5c01580251cfa193c7258b251dc939f628580331cee3b9428b85111dd63ba473dc2031aa939e63278e77894e110273ac2e51ce703fc76e4e7183fe0562737cb231866399a735c2e905ee39aa736c2e505e2)))) (q (q (ReplayFast.packedGroup 6 0x3bac0f486811dce12342ba80c10f3a212441185c30a16220e30b845b1cee0fa477248698052094432386491db11f5e3a983650791094612886471db2044408a820b0936125c2ca85491da6125c773849b1dd615d424c8eed0cae3b6424c8ee50c862bf22a4c29d164909460a58ee104a23b7c1a989ae84a3125c0888ed30c8e3b647738489010e0bb4033879d104643e43c082510aea126c77542518912116c1f483e71dca3b8c2228e49053a01f20a5c6471db2019c0888ed3010e0bb40f3814b0416094424484a70952128c3ce8ee51dd63b9c4118575111109460a5820b02223b4c0f386471db2021c08a811305da00a40da8d5304a218d43228ee50c921f5c76d85490d0a3bac77384910aea2e523ebc2ed04820e0c3e487cb0f8b43cc1594649836a0a6c14e8edd1b5239222a4c6830d0a1b1c37f872b0a9221a2128c029004606d406f814b0416044476986471db2045408980310b7e09443eb8ee684a300c40a582510c923b9410581111da6021c17681e70c8e3b640338113022a00a401181b501be16fc3ce882307d2019c0da8d5308b615cc43486ff0d061f12434c7510a5e17aa128c14b04160444769808705da079c3238ed900ce00c408981150052008c0da80df0b7e1e74411825121b604046a98eeb10d23b9c2ba932107063b6c34186ff08b60fa477285311ced21a676987d780ce1a143e2c7d71db516fe6a985bf1dd612442468ee51dce39dc34087c48b7f06d46a986491dca16fc2458ee68b7f16fc26086810d6e1bfc29785e88c9314b473b425182961e0c0888ed303ce021c17686471db2019c10580c10052008c0da848904a2037a2dfc6d30d021d4437f425181fe380c76e420b804600a40da80e12219052e0888ed303ce191c76c82ed0202008c01481b51dda052c07080df0932126c24b8ee51dd63b9c32187490aea09442868ee9041621a44f0420b89363bac24b8ee70aea02dc86d8849032e16fc10581671da909469668e9d1105052e776864902960444769808705da079c3238ed900ce19443cd884b04a23bac31d874905da2782128c6510062481c7728edf0c8e3b64321806702223b4c04382ed03ce43e43c090f702d2094472446518226044424a8493091e3bac7728ee720ee28aa324ceed0c8e3b640338111004600a40da86490de61cac392865109121254775904d0bd1194631a8eed1da6079c04382ed005e1e6c060884b21b61f0c35987491dd6194425090370d221a6415d465183ce04040118029036a037c2f585e90ae617b411a819b1daa0e7c10b4649822a044c6a986170dfd191e6198e8a8af3192432886fe85db0b8c0178e6d05da0a221adc0ff01f20d6c76e42ed9d223bb42bc8ee51cda040401481b51aa60d0c19d8e9f0c6a191c36386c90c9a551408a84e31da217ac775924d1dce1a141768eda9d3f39b4171802f05153a4673682e3005e0a2417b8e9f1dc115e67368e910af20cec73680311aa60bdc1778eed1db6193c34195451ced3a7e6028e6c9d2339b41718e8b805e0a22744d24d1da11936323864c9cdb008c76c8d5785ea3bb40da849d1aad0bb673682ed1db139fe3ac86f30d1139ae0f789af06a63b82733cd6d1da9394e17a85170c86394a663c493091e3b94773809310e10eb63a38ed503be0d0c0618edd036a3b7c1a88ee11cd60eb2620c1df0202000c8738da722512e0e14c811e955b0bfc88647b785e20aba3a5d36f085115ae1a293c11f3d156e85e931884a301dc003842a836b09447248b411daa1d2c774855b0f5e2e0c7688e83036a3b643db856b15592e0e1288b25935639223a5c2511cf9156e40b82511c9206d476c844f089211347748ee51dc618f49e8850d0a223bac1008ed084a306d476c829d0ab603a476a81f303e207d47688ed31dc20d14128921520d600143c1807a8ab7156c0da8ed9053a076c3a58ee50c7a27f41798ee115ea15aa3a5cb251dce022c0da8ed9053a2e0c775855b088e3ba403e877d0f021e949648ee103fe07ec7688ed30a1e439c3a54b25836a3b6414e855b03b6110c771803f13923bb459282ed16cf1a1476d4b25836a3b6403381db21be021c76981f903f62c924e4c29d05ea27222adc1b51db20a745b38eed016e2e0c77584911dca156c601c77d00f92e0e0da8ed903b608041018ed126ca3b825b3c0b7017e06d476c81db092a3bac1008203164b26f47704aad868a3b822add0d70f4a02fc0da8ed90ab618d43e4827d05023b6c0078aad1da20d1477081f504063b54775886f0a1e3a7a556c2011dd612344afc6851dcd156e3d29107016e06d476c81db12be3b842ad8eeb04024d94768495f83ea07fc0fd82031daa3b448738eeb10de12342858a2b1dcd156e05b80bf036a3b640ed848d1dce26f40fc8ed30d0a3b6c120855a8c9703b40758ed5168239222b5c1db03fe07ec1018ed121ce4e54775425385d63a42128c1f303e2300c76841b584a2094c7248c330369094e2b5825103e63b54074806304023bac0fc8ed303fe3b8412981db018e036403a877d0f0a1e0488387e50c960a24591823b048e3b6c76b92531ae20ab476e8495057a0ca436d8eec8c9730cc128456b84a2036406980cd1aa600f401f8ed71dc6091c14582890e5a0d7c0a98c4684a3094c768864b1dda15ac724825112be2ab22bccc051dc10946768825303b6) (ReplayFast.packedGroup 6 0x3bac28e8edd054a1944359c0fd030919463c287e50efa435c05b848904a205040118029036a037c3288ed90c9e0c1c3fa8eed1dc23b6c129839b0009194612886350282019c7688023036a0d143e48ee1254e3b6a28ec0671da2008c01481b50d6509460338ed1020200c424c84410a161124724851d017a02dc09f90c704a114760188499089239242218ee3007e019c220850b1da204040118029036a194477581ed027e147483580e101d61e0c06f8edd00f60bec3224651893205040338ed1004600a40da86511dba1ace8f180ff1dc2457c1a28ed88ca312642248e4900ce3b440118029036a192c152851d03be07ac76a8ee101fa47843b54645853a3b6228ec0310932110428583a980ce3b441768101027e319483580010a39050624c814120d61e0c2248e4907523b743258f5884a3110c89c8ee28283019c7688031036a354c3288ee10d6602f40ef81e507523b547698edd1682045c08c8e4904a23b6414c81410882191407e876b90023bb20a0c0671da20404285814084a30c1c12846b380ce3b44080813c8ca3019c768810103d604f21d4c0671da204041d482ff05f60bf417c8eed1db23b8476d863b263242f43d6922c875f432c98c43a980520c3e0da887084a300a401181b501be019c768802f1aa607b40ef81e51dd63b547698cf9022e15e414540058112019c76882ed020200bc0da81eb000a3b741288ed905f60ab43b78cc71dda193c14542ad85f60a9e0178e5c84a3019c76881eb011201941768345054e122425284a701823bac77687fd2295064e32490c8800b019c76881eb0112019417681010062064c76982ad1dce001476c8345061e09443fd90f907520ebc923848d07961d1c76a8eeb23da068482e430f8912129425392db1dd60c3c776400583263b4c08c811700ce3b440f58065005e354c2bc800501ba122425284a705224b6c7758eed06860c3e3ff914a800b354c0c98ed3022e04642bc82ad1dce0224018802f08821944285848f000a3bb41a192ae855b064c7698119022e00c40178d53093e0ab476c85790882142c2a4800580ce3b440f582ed02024c5c3d387ad20d643cc3ff87830752491c76a8b411c920acc1588005061e01d2156c49f054f019c76881eb05da04040188241068a09443ec82b284a343a43e68145234e4c620c9c0671da207ac1cc82a70202063c128819b0ae60ab40c98ed905362d92156c4a5093e3bac2ba8ee68327022417680671da207ac03282a7031e0ab4060906b25b6212c018802f03263bb43288635239919460338ed103d60bb40808031005e11042858647a1fa15261a1828c83270c243278192855b019c018802f09120ab4957864f0676552c22042ad89123bb424a848f1dd63b9c41492a50df641da128c7b50f02110c2248ee3248639220c9c29108820d0c285931e82971ee43ff87dd0f6a1f341208345055a09ec187919c80cf052c0338eed05fe3b741848ed903260444769830b1dc20c1476d83830482192c1768edf02d2392403e877d220e0aca0c9c2991649019e0a581931dba0be417d8edb1db2191c3e580670c6a15243e440678c8e052c0c98edd05f63b6403381111da6094404382ed0ca21e544d58edf13663922323c1111da6052c0c98edd05fa3b8417c8edb07060bec76c824105da1f120c9c14b01ba04540898031005e354c0c98ed90c8e3b942bc844102aa0a32323c1931db2192c4d58e4909260a9476f81111da6094404382ed005e0d5414686350ed5064e14d864b04a2052c0888ed3010e0bb40c98eeb092a1acc724863b16823b54033864b0f361f945ac8edb0606191c77046b384a2019c0888ed3010e0bb42dfd14d21f1064e32582ed003600bc0c984930ca23b9431a844308923b8c72486d7248628143c287e510c20c4c8a986748327019c325825102960444769808705da1e6c3f290bd03263b842df8e4916823b54323c6d7111516fe128806702223b4c04382ed21f2052c06e80310b7e2ce477245bf8a5a110431a87928327037406483031db6090499b81931dc909460a580dd0192044476982ed004600a405980bd03d207740f38eeb1daa3b848f08b4125860c1c7768e491dba3b6414c81931f2e3b920c9c1b51001052e0118029036a094406f89af0b7e3b940c98eed0052008c0da825101be191c0a584950ca23bac30b852d209a40b4a1c84bf25ad052e0888ed303ba1f5c0c98eed0052008c0da825101be03843238ed900ce021c176879b1096052c35947d783263bb4323863b1db1052e0888ed303ba191c76c81931dda1d1c31d86471db20444769808705da00a401181b504a2037c07088690296222477045bf83263bb44348029004606d412880df01c2191c76c81111da60bb4321849313c1064e4348029004606d412880df01c2052c77086471db2019c0888ed3010e045408982ed0062354c4248afd1dce27f43eb85bf0dfe1a0c1e48edb0686055412090bb0f961f34879881b21f20acc0c988828faf06d40a587d71dc127f66a981b5022604540a58ee115fa3b9c31a864513fa3b9257ec6810fae1bfa4fec8690052008c0da825101be03843238ed902223b4c176848b13c327f40ee89af81fa3b52444d15521c921260148023036a094406f80e102963b843238ed900ce04447698087022a044c17680311aa61d1c3a987570dfe)) (q (ReplayFast.packedGroup 6 0x6d410580dd06020c1c17d8edb1dc23b7404481eb0c961e74411835b06c63b54156850b0a22178c2ff8ee8855b0ab431a80671da2019410582fb1dba192c17683011db602241838ee103d643e487b8005085e3b921b1c20b01623bac1808edb01120bb417d8edd0c96019c7688065060e3b840f5879d10460d6c42b87bd01ba04040da83cd06c63192156c0b11dd6082c1808edb01120bb417d8edd0c96019c7688065060e3b840f5879d10460d6c42b87bd01ba040401781b5055a3b541e6864706c707ac28587990bc50d6e0a08ed3000a3b942b9858927ee3b9a156c20b06023b6c04482ed05f63b7432580671da201941838ee103d61e7441180dd01623bac0a08ed3000a3b94156850b0a223ba42ff828d20ca3b9c2b993f6855b082c17d8edd0c96019c76883071dc207ac1808edb01120bb4080802f0c8d0a362509350841702c4775819b02823b4c0028ee500ce3b441768101004600a401781b5249e126c76a80df03be03e472483a90a16144477485fd0bc61624773808b0f2d066e0118029036a03843d440b1805e02c476c819b060e39740588ed903360c1c0338ed103da0014772851702823b4c08c811705da04040178d530dc21ebc40b820b21fa0224045800d1db63b9c218863505221a1c1b186fe841700bc146419b81623b640178ee10336082c3258edd05f60a362a486350515082e770820b000a3b9408080671da2066c37087af102e43a40588ed903da145c0a08ed3022e0194176802f21fa35c40068edb08620c0431a82a705223bb41b692830e521d244ee420b800a3b9408080671da2066c37087af102e43a40588ed903da145c03282ed041643f46b889ce8417050476981191aa6192c76e82fb1eaa18d42a4419b81623b641568edd0c960d0c0338ed103da00142d681411da60464017828d05124e0c72d40b186b63b740028ee504163bb432183af00ce3b440f6851705da06d40cd80b11cae0a0c1a1879a83370d6c76e80051dca082c7768643075e019c76881b5033615241a187b8875f001477280671da2040417c82fd1db63b841a283af0dc1082e1ad8edd00ce3b440f680051dca145c176810105fe082c2e1435b80ce3b440f680051dca145c17681010c960d6c77685c3854e31921adc64b00ce3b440f680051dca145c17686430536052a153c0890116257c76d419b80ce3b4417681ed000a3b9428b810118c9052e92f89f9086105060a58140831f0604724414b86b63bb40118029036a0bfc8ad835b093a3bb20a0c35b1dda127476e864b00ce3b440f282ed010e01940cd879d109a050476c818f068a3b841a1814b06b63bb40da89b91dd60f240028ee500ce3b4428b835b1dda07940188d530e8e170c2b985751dce119433d84710e89066e0338ed102823b640c783451dc20d0c76e814b06b63bb40028ee5036a12444dc8eea831f3b740a581411db2001477280671da2008c01481b5031e3b840cd848915ba037c07e8e4910da3b520cdcedd031e3b84325835b1dda019c76881e5010e001477282ed020206d487e850b0a2e14447758d551dd1063e0a5864b02823b6415380671da2008c01481b50912037c07c80fd1c924e1476a414b8c960d6c77681411db2019c0c795751da207940028ee505da04040da80dd06160c147708edb068a0e0c0a582a7033612442b98eeb0d9e17ac88584df22090d6e0a08ed9000a3b943b5835b01ba001477281411db2190c0338ed103ca04040da82f905fa3b6c77082411caa0e0c1a28e530a16144443d8eeb1dd21f2c3d993ab03350d6e0028ee502823b6432180671da206d4322835b0c96152476e87b9868a1e6e6ff8ee086b7001477281411db20d6c3b5cb3f1db90d6e0338ed102823b641ad8edf068a3b8432281b523f10d6e002835b1dc919160028ee50926050476c864300ce3b440f2808705da04041a1876f0a93001477280671da204040118029036a038406f849b092e3bac9268ee6828300bc0a085490c96272c76e4549831e0504322802f0a920a9a328c49b0bfa178a322c0051dca019c7688023005200bc0da8489092612447768eeb06121b0c8a2829101be0cec07c811b1c92138c26f83ad29f505060178141060e3014144435b89260a9e0338ed1010e0794128c10105da1dba0a0c18f000a019c7688023005206d40a083090416094424480df01fa0d6c07f80f91daa1df476e87a521b20d0c47e425180ce00140c781410612082c76881e5010e3b9403282ed0202008c01481b510ae03043be906b054e1b8477584a906b6037a0a0d57506e2194c37c811a800b112472482510c6a05041a180671da20bb40118029000a3b641a28ee11dbe191405981ed03be07947758ed51da612941e98b8525863b6c76e82410532354413e4645800a3b640338ed102820d1477082ed04a218d432284491c9219441a181b51dbe1dac3c9d1f91db91dae2248e490c8a094431a82ed0c960a6448487928ca30bf41818edd1db6192c14c8b58800b1124724864504a205041a180671da20194017864f21662c8c1448eed1dba3b6c18386d70c960a9477081eb000a4b6c1cd87e516bd191632284491c911916328848902820d0c014802f036a191406482a5053a3b748af8ed88c8b0a2432246518ca202dc03e46518912040405e80671da21df43d2813f00e605042238ee90a1e) (q (ReplayFast.packedGroup 6 0x124c2268ee307ca10ac40a90bd05b23b6417a828101f2008403581b5167e3b744d58edf1da20d1477082fd07a2037c25893c4850303e403581b505024c6414d82971db63b7476b916705f20b24258832885b30d8c49e84491dca124c2268ee307ca10ac40b80f900d200845a08ed5036a4b9476d82f105b239343ce864b1dba457c17d92df09620a2c1768ccd06510b669728edb27c24f7476e82d91dae0a8415f8a8686c711247728493089a3b8c1f2842b21ee01a4353802116823b540358005036a195c1b18051048e00d430c865306ce1cb4768907f164642d40ef8edd1db63b843258d7086c71a9c22486571dca124c2268ee307ca10ac87b80f900d22d0476a806b036a3b5ca5e82ed1cde2c8c3fa8edd0962192c36b82a111e639341adc2eb21f10bb622685631dae112477284931dc60f94215880f21e603e401081b51db6320c11f915f05f612c419482bd0f6d0b4e0b48ed0855b0de40ac42a7836a4582141ce4d06863b743258005036a301477083cd05063b7c1aa8357069a3b446968c4125c10a0e7708edb011e3b4c1c188d88287032496c8ed70f0a1f941418ee102863b441aa82a682871df41418ee101924b6476b87850fca1e940658d5303d60a9c1a18357069a050c2858511180d0a9e8208edb01fa494c76a428381924b6476b80e1036a0d448208e051db5094614c864b2299082e76881eb137906860748e66828b00843258edd036a01cc0cd88711dca03a476a8ed1028a1444774817f1dbd051676880210c963b740da8073033621c477280b7016602d40a28eeb228a126c0378ed90c9218f46d78dad0855051676880210c963b740da8073033621c477280b7016606840a28e8700de18f476c41a19026205c835878702864e5c1a18003185d066e72480e91daa35b4768864b1dba0bec76c82fd1dc20d1414e82ff1dda18ec17c8edb0f92435c3be87cf20d602cc09e800300f505160da80e10042192c76e8aad1dda21c406f8ee5092e2e241f48ee68283110c771803f0042126403881b501be21c407080fd1dba01d476a86d70efa1e1440c87e514c6222c77041198bde396205fc1b5004201c424a8eed00ce3b742468ee7016e110c771803f00ea1e0c3e1877d017a111c77486c31daa17bc34282171db60f2c1e691a91dc102c60148eeb09223b94223909480cf03fc55640299daa392405b80bd017e019c03780291db23b7436d8edf01623b8414e8e0b06864322058c0711dca122c77380b7017e01bc76c80d5018a12246a98345227e3b5c19482d30e8a17e423884c280cf00840da92bf016100a601481b500de019c76c40b19daa392476e8029016e02f424481b501be02c476c81191dc20f340a28343075a05042f68b61042e000c0c7c7c10f024a520a0c3431daa0f347248029017a12240da8d530bd2179c0a0850b1da6050c3d687ff233a3b6c3419309069a3b7a0a2ce49005223f20a0c489036a354c0a085e882333b5472480b102323b620a0d3b51dce122c772864f0a560a2a08cc1b50eae00a460283c8816300a40da806790da4e141a189b91dc100a6184830b1db24e1477040059aa600c40028ee502823b4c08b811900521224249849109163bb47758ee70b12119434086ff0ea212d49da402982823b4c0338ed105da04040118029036a02c4775818f028a066c77682a70952037c07e91851daa4e9476e419b81623bac0a281411da6008c0cd91851db9066e0028ee504163b6432180b11dd605140cd818f00ce3b44176802300520a6c0a581df249e3b520a2c18f04163b640028ee500ce3b4417681a1028a0944776864305063b8417e83031dba3b6c14d87c90fa6205c96689a71dce1794771414581ba063c1058ed901623bac0028ee500ce3b4408080b30c963b7428e82ff05f205147768edb0f5a190c2ad4251831e082c76c80671da20bb4080830b060a3b8476d81eb068a45ca0d0c18f04163b640588eeb02823b4c0338ed105da04042c48ee7011606841288eed06163b840f5915684a3050476980b11dd616247738573031e082c76c80051dca190c96a41a181ba063c0588eeb00ce3b4408080b30c963b7428e81450f4e206c1ad418f84163b640588eeb000a3b940338ed1036a142c2888ee9031e192c0cd8edd01ba17f428e82ff05f2178c7768edb0c864c649b3835a831f001477280671da21444774850b01623bac0a08ed3004600a40c781df03d63b54770924f0bfe032406e92d320ca0edc0d08a4c831f082c76c80051dca0d8c770818f05fa0c0c1858edd1db63bb404482410c860a6c99e418f8a16063c15382ad1dd9063e0338ed104163b641288edf06860d8c77080051dca1444774806505da06d487c878107520ebc3c98299031d0ebe1058ed902823b4c0338ed100ca0bb40178b5904ee3b6c11e9083170a3b5c95d82bd079642e476e43a984f201f473e425180ce3b4428582ed020209421b1c0671da2142c1058ed905da04041a2825184a23bb4153876e84a309440338ed105da04043b782ad800a3b941058ed90c861a9c0588eeb02823b4c0118029036a0224045893d1db63b9c250858901be53ec343865c84a3082c76c80b11dd6050476980051dca06d406e82510112022c76d8ee7060a162477685eb0d0e190c32e893c84a3019c1288ed0841702c477580051dca019c768806505da) (ReplayFast.packedGroup 6 0x392476e8a030482392476e81431db209443e088430232004c772852d1dd6148c7748edd02863b641208e490532142c00380e1019203f476a81e30bde085c76f83cb079a3b841a995010e8e02fc2e040139dba050c76c82e70482392414c81190a16052c3be880d21ae18f413e80130859052e1208e491dba050c76c8299000e038403e41438232001c0648d5302a2050c77285290a624c8a0a1c11902a23b7400380e10192090472481430efa3c7460541438232054476e850b000e038406482411c92203476f816d27d21fc47748ed71dce0a7c78e81430c6a10bc2498eed1c962d9a08cc005036a056469f81191dca18f40a28edd05ce0904724829902323b9400281b502b22b4400380e10ec9051607f80068233359400281b502b22b441a1800701c2032c1208e491aa603f407f8ed5031a3b741aa835306b20d3c76c8ee107f20a6417381e10c6a2d3203cc5450a8e324a003c079000e3b94038814503423b6417382411c92192c03181b50932046401080df060a3b6c044814b21f21e049218e8c829704640038ee500e212640da802101be0c2c77083051db60904724814503423b6414c81e1052e3b5485d90c513e9046677680071dca126403c814503423b6417382411c920a6432581b504a227243f088670dae18ec40082530d620e8c7704079800e3b94038814503423b6417382411c920a6432581b5091201e41058ee1254e3b6c08c8eed08863b8c01f80750efa435c31d87c882330464775814503423b64173864b0482392414c807904163b840038ee500e22c9a08cc14503423b64173864b0482392414c807904163b840038ee500e206d424a848d1dda3b9c18590ec80f302f40038ee5048239240a281a11db2192c00281b515a20564291852d1dd23bac24a8eed004246641288ee10f823b7c0b281191da9001e00281b5029602f403c80070a162b440ac414b83423b6431e82411c92051414c82e70c961d92003c07900da052c24580071dcd052e0a281a11db20b9c1208e490532192c31e814a800f06d4876814503423b6417382411c920a643258f971dda0c1431e8edb0f921f4c86b88170efa10b40038b8280f310940a281a11db20b9c1208e490532192c0da8ed11dbe01e431a82a71dda1274010876509223bac0148601055a0acc770875723c217a40bf9369270d0ace14c83451f3e1f3c86b906b0efa4c5c0018b82855b14440bf8ee8854f0904724814503423b6417382990c963e5a03cc14503423b6417382411c920a643258063054e3bb43218493127a01e2153c14503423b6417382411c920a64325863d21c23b9c34282d31db50a5e0f58ed1028a192c1a189b6834306840a282411c920a941848eed0dae0b8c1848eed06023b6c1838ee101ba192c1208e49052e300c044864b0482392403181b5220e200c40c88571b221abc0f781e71daa1d1c1d38eeb1da618042f382b3276a15cc00993f91dcd0a5e17183091dda0c0476d83071dc20904724864b0926123c24a8e8f1dca3b9c77584431dc6490c3be87850fca222c18a8ed5079618048f681af23d63b4c98d93b5051a17d425b934d1ca22c5a0d0c06f036a43b4773829703423b9214bc06f036a126414b41a180de06d40d08eeb09360a5e01080de8503119c22c41a180de051432582411c9206d401080df093a3bb431c82eb21c2068476f427785ca0a5a0a2c1451db9068673581ed1da1066e17c8e80828b09047248005036a00840a286350502066c76c82a725be068476b803d09323b9431c8eed00ea128c254877d1dce3bac40687f11dbe145c67e8cce8337051401081b50c7618f47768ee505fe45e20a2c2411c92066c0378ed9053a23bc0cd807100de01b43f6814504ee1cb41b783d100e201bc912865684ef3b7c0cd814500e201bc32b80d5036a382c1e883c7261e0cb20a2c2411c9201bc76c829d00da051477082f30415066e01082411c9200140da8d5303360a741518ed91dae3b7c8af907f048e0d5c1aa8489069a05146238ee309323d94772419b855a3bb401082411c9206d413b8ed905b2459c06f8edb03360b4e6a887c884ef0b4c1568eed0042090472481b522be0bb4772849709363b9c77583e91712205c3c3827720fe3b5c01e807a84ef090472483e91712205c3c380210e5a09dc03d42ed85f6008418742d3804206d41768ed9054e0bec96f8ed703420b4c1208e49007a122400281b5203a01d4773877d09422034775842f1d0e346466742ed855a3bb40108241036a0b648b380df1db6066c3e490d70efa09044e642d985ea00841208e49036a037424481a10eca0b4e4388ee48343090472481a102890ab601082ec85030904724829d05463b6496f8ed684ef090472480051aa6000c01f803d1dc63b5c83f8247188e0d0c1af8e88848309041b18edc848303e4169863508923b941408eed00422d0476a806b000a06d4325849d089a037c77182e306120c1418583e51db23b6c7708b370536022412087c903c23ba413b87d31cbe205c768842d0a160ab2169c0f908923b9416c8ed90c7a0a04776802116823b5403581b506c63b7414d849d089a037c771830506163b6c7708b37079a3ba456a8e5f05a60f621b1c2811dda008403582ed836a019a16cc2811dda008403581b5061203e48864281850218e47414297857e0c4a140c4491dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fee06c87fa88af122c22b476f8ace1dba079c2cb01e5220e15e897290f703fc8f848798c2e40b2436c8dd138521a60718eb290cf0c7c4ed4865819a49c2426c0391ee5212e2ac8ff89093125c49d48398a1a21923d0c1b10f41134634984d090530dd44ae47d78e661f5a1abc1c906ad0d6e0e0835a90471a548fb481b8e4e27c240ac6931f6520060428b92835b07e40d647ff89524e323fed34929e51fee1db94d28feb169ca2847dd81d6495a3ebc7091a0d129e344868f094e4fba3e9c26f04e6092498040f181e24ec20d4c58903511f3e02d909e8f97039443c47c583ca23021ecc22107b11ee61608f488f5307ec953479d8dea4f523cdc69f223d0cd638c83348f330c249f447978a8e52ba3c9c4d50c811e462a0908126f91dbe099841b0a091dae50e92768ecb168c692474f893a00223a3c59f27d51b662ed86d90b2216340fd86f50ec11b8636986d98e8639fa369d2290b211ace35880df0bb63c9a358c5d923f51abe36392410d221a6482946ab82260cf2350c611082e4d52326c68f0d120c14369464b8b4a1402324c0cb0192193436946479fee4a8a322cfcb07063f6a321c307052110c6218875c8c331a5431945cd870e2d2a2e1c54526f917061c38ac68b7f0e1c5614563aa322fe22adc1df042115260ef91288a571b643a245298df60cec19c8eef26a9147620b86a08a0f1e448578155256d10c61ee83db21a21d6a216c48f1cc510ae0ef903c883f0dd44ce43c78d6e4f921d7c54b106e20e440687c1085202f405b8210875b12442f7850d085249cc2a543a9901e1dfc21480b700ed0e9e14f922e87470a8c311807b2696102a0c7c18f0ed90de6082874e86cf075402a81d286c749443f8435f80c60a6417390de834f042c0d3435b821607c40d3435781e20d3e02a80aa861f15748be42f98d6e48ca176c68f05be128c99742d9997a3482169c5cb0ce50ace34b935a855b011407281b3255a065a153c6b70eb50a5e3498fb31df214ec99f428d8d76475a141c41f0a0d09ee6358be084a710f49a1424f876a1732120c09300de0c24a3041b58126128495e41a983fa538a0d0c6f50dfa0db20c9d53f0d15052e18f83da828b106428286f926a9050e37986f520f9050608391ac823319bc57740fb8a86515a05fc699223d02e6375874481630e245cf4029960e346a009c2030bd1002e22e91fc80130c2c960400781da0d6a002c475015d0006002834300123b6400080071cea39a2002c0091db2004c76882411c9202e4000800701c200140da81451dba0b941748edb1dc2093c7ac800b1d2e1df2005d2c521060f0c2ce897c8013001c00080c51aad0006003800901fa000412080071daa002c77280131da2032472480291db205040588eec805300a400380c91816090472481451dba00a400380e1019206d478e87850fca02fc76d92531c0a3b8205fc7850fca1df440c81451dba00a4000800b1dca001c0709041209e18d477686d704a6222c1e58ee12a021d1c3554029800202f40098ed1000e038406580c90186090472483430052064c76c40298686002c77280bd00263b4400380e1048239240148ed701fa03fc76a8edd053e0684877828321ce1f9412780bf2b1a3bb205fc00701fe3b7407e8ed500163b9436b849511163bac0d48ee08053001c064800b1dca091c00982410516193c7768e8f0d65002e0098ed1000e0904249849101fa3bb40148eea801309047248145054a3b72000c00900023b640058c050482392485a81428017052c00540b981fa001a005c00900023b6400580131da2001c07082411c92018c86f8003007a1dbc76b83430231002e00281b51aa6022404580871db63b9c769824f21060f0c34c85830e890006005800900263b4400380e1048239240a28edd01720f2c00087830f0a03ec3e187e51daa0c440ef83972aa90006005800701c2090472480750296000405f40fb87a63b7a05cc00b0012004c7688007017203ec05f414b800e004c76880fb83be26ba05fc00b000e03841208e4900c616fa05cc0131da2001c07082411c92022404380b91db63b4c9d190c88017001c06580c901861922004c0131da2001c07082411c923b840f58009017e3b62004c0131da20904724800700163b7407d8ed5001241fc76b888d0482392483f814385463b5a005c00904823924005829f0532052c76b82471db1002e00380e1048239240098ed11dc207ac00593651db1002e00482411c92002c01e8ed70233091c00380c90511002e0098ed11dc207ac1208e4900c6001c07090df00123b840098ed1000e0324044800100163b6c08c8ed70492052c0a1877d21ae09449f48ed884a30d1413d414b800e03241208e4905320a2476c4143800e038412080751c91046600480131da23b841208e49053e046476c834511a1046674a800980263b4477081eb000e038406282411c9200141a181191db2050c044808b00123b6c773824f02963b8c4a38ed701fe068476e420b8bfe0a320d0c13d218e3c720a5c0071ce6050c00480131da207ac1a180131da24d7c1208e490efa490a0a1c34300263b440f5800701c20904724806310ae43e43de90e900263b440f580070482392400281b501fa03fc76a8edd21b20f347698da72aa904660098ed11dc207ac00380e10482392405fc29d26c9004e00380ff0482) (ReplayFast.packedGroup 6 0x13bc024873510fa1fbc00b80c50156247c1e5806f00d600941ca88a911660cc41c984031172477445e827929520d2c0f08f3523a2393a012c1bb1145008e10c8bd500c2247c1ba801501aa24cc012802312822494489892d0a8e411443f8885105621544e1811d24d2157449585af0f210096038806b2042159c06984ff08a1008e9b9821901aa1d04030891f06ea008c06b838712da0e542d488aa80470054038806d004e008c01285ad27c62a1c272818281af247c10c806106ea24cc06b8955136a1c3c3cb40d7923e035410c84670b5608a40308375002a1d0449980270046009406b84e50526060e19e86ff0c120e1c4b7894924c225d206bc06d00d615740c2811d070e25bc4a485470991018610c801500c2408448f806d0aba2dbc114896280c3035410c83ab123e01849a08015126601bc03586f701ae1cd444288550666159c0c182070be6544c2d683d50eb9060e48f806126821bdc39a887f105601b403585130306167408e89c712010cce48f806f00da01ac0c583331d71035e499806d00d614fc2a2818b090a24aa069c91f01ae034c036806b030a4a341e9890e81ab035410c85670e0a035c062807100de01ac2288415098630148f788468a2701b40358023002e4d62274c8b7072a24aa149c9e713ad035606a87470a25035648f8229075608645ea80d701a6008c00b80d50aba566c27483c30e8a121c0ea40d584322f546028c0b13620a4c0bc81d90c1a035434e806f00d6211a06ac91f03b2301410c8015018a01bc0358017015a03541e8884681ab247c60280d5018a1d6c1ef83290a3a14ac4748ddc8c1b247c0ec8bd5180a00540d783cb01aa031403583990eb60f7c34e83291dfa14ac46988e903c235d469d803b0c191a7648f80d7018a0c7c05384c28527247c0d780d701aa031460e82930e8a0e6434e83df065241542614c05802e0094602826c8527247c1e5806f00da0a4c6178fb71eae3e9401e8f348527247c0358ec11d260f441498eb0985f0a5414c8fc307a23ef260ec06f00d6005c01292451a9a37dc14a8de4981701bc0358c0b180a2442480c9011249302e037806b002e00941368910980f1a64345421989760862289c5131145301600b8025248a48ea5ffc5a312331c0c932474787160e5448c4219923e01bc0358017004a30142b6874717fe0f4410c87030bf21a8c136884684332ffc48f8c0507a201bc0358017004a09cc4234213843202cc1094bff97fe457448f4bff896a15b43a393a10d3217e438287032a151d1e48f87650e8e2ffa602c56d180915be2b78c05923e01b403582370315300e4f390788d3b1a74acf4bff923e008c00b81372625271e84989c697f7165c94b48d380de01ac469429380de01ac14f82931d412f86351952a97ab0054038806d00c2157481893e297530a747eb4b95816601da5c9d0c70f892df62a38f9128351dde2a1877696df01b4035855d0315271e27889c6946b08b4a8e4a2380ba53224a9ca23146a2cb237bc70d0e1e254a1b8c6fb0dee1bf432c94dd06e114262d385088acb1bcc37a856520f905162b3814496d71c1408684f70f9d2da630a82470c592d9e5b48b6f0a862daa5b2d1e1036a1a2249ac08f28251d2e3ac83c8801b24d4006874a8b0b161425083fa96bb19a45ae48d18e1a23425b0c59f0a112d7e8b493f696bb31fc1c38bf2969b2d347b4848d1ed52d36248848b1ee12ce6226824716722d325acc4ed07592d36123828b2a7e0144136918704e51416095850487070e0c622440b89da01242054b4b8dfe138627184e096830c3c26e943289c3138401a4b3f8a8e2ba259cc05104e6183c5ae4b378eb617aa593cbd5126e2fea592c5430a8e2bba583c3df13712bf665794ff19712bd60878bff04e52b7602b827295a30e2c1c38a3a956f335468f8d090a8233b24facd1719fe16d469547a18f4255844fa4aaf8d32187c15b868a955b2bd409f4aab80ea213401d8000950f14fc95889b094c702449f84a578a1e1f12529c0eb054a448c9214a4da8fe346a521c61d0c3e04aa38ad04520921c52520c3950726434a51cc12903a1014e0298422943b2df45bf865f16f1281628887f093c327840e849fd83a207642ce925a93f341b43e249f5807603a403a49f18922276a4f0d33b0359022604482e521f127765578ab70a8e2aaa4edd1d9007e32024e7c45722d21fc24d5c6a31356333477749cd8e5217243ae49c9aad650a24e1c547212526f6363924093730df40c349b7894611924d9cc2305c126ae4d5862a935f00c400f813692c7005c011806b12c526ae935826b0c65269e66694c692bf257c3e0497d8a760fec29c49739752295c0908c5692c704dc0c4495fa1d21f121cdc39b14b60e94520495b89a64a822b5c95b174107ae0f5856a87370e7c1cd8a4292bb1bec19d94c692b70e145da42f398ee0e1465642ef85e60bbc7e54957a0820a4418485f49277112c2219368911f0e7c447490992ae256a47ec6b727e923ce51c8387072a294a089c1131ce123be1d2910e91bb0e9484d48d997a20e1c62d48d18e1e1c2460e4133997a344a095c12b026600d23e5c1dd0f951abe30b86ae8e9f03f43a7430f8e560c3a44ec1dd1139063e01f818e84a30bcc12847138e2651c2458c705116123060449016911b03ac7ac48898d26258a3fec7fd1f1d)) (q (ReplayFast.packedGroup 6 0xd2e01086b7069513862068790883f13842ca43eba51a0fac2cc8fbb246a238c0c542f38b2e1d12014c41f005225cc569866905e525ce330866f13f51a762a3869d150520c6330866f1602151c57342718066007c138482987b60f741b4831b1cc91eee00d80ac8d3b19a457245798af21a7228dc51b15fd107e4da80210232107a374ca4d1a1d1a7658786691a4d17ae14b866f0cd22dd45f545798cc219bc58a451b8cd2345228cc21d0b3a067c97a43c580660aea014c9b500520dd401083c5093a1b6c36088290d861a721e2c9b50052008408c89b5005256541e2441f86ea26d40a583c5883e0d344a943618042121437480de869b19bc14bc297070e0e4c53f429795220e2453d420d818e535209dca8d28e504661d983b1050900a64da86b50e5a4cc40148443291a0832014c021136a1eec143813b0052080c1424029827616b44da807f1f1e0a5c3538acd097604643bd94af00510a5e4da84b1136a3e3c03f813b0976046401087bb050e0a5c0fb820116ca16b439686170ca61124223834d0af10a5e2f485eb01be15b411a85ca850b12c425f80de827708344da87bb02760d841a88285050e4c3c3968021096e185c35a82970ca6167422383c4841b562c54b413d8b1a1d0437f413b936a12ec25b84b10f760a1c01084bf01be0534396807f15f20a5c09e930f159a1cd443f88851056215409d8c0315b62bb401484f10bee08344b98387147904ee4da807f261e2be425d84b709621eec1438021097e037c0a683430e5a0a5c09e81db159a146428d813b0b6a28ca28dd48f14651466ac58c1c827b067ca99413b8e6a21f4418887f1056296427884c720f204ec28c851b027a41b42594af989760462576caed0cde339a08cc119106a19bc495d4f719b520d6570854515c51eee4da872d129904be31b94a2823351942a18547023101fe3968021087a05442ae85cf286e0c3c9b484df09b614943dd948122160a140fb892b00fe54d4228812f13fd15e62128579098a20d2566c70918092a5e5228c0a911f0e3454b4835911e2b343378835193d2b3641a8acc911f20d457c866f1806223c62d4af995f2223c55e4c1d959a19bc64f4adb95b619bc6594c0b952619bc5da4c058e1a300e681866f15f12f562f48b6f83fa164a1a6c34d03152dae16d8add05b9149637c85250ca52d96010873f0dbe45845a5c0bb2199140e7d385028b631c242d84b418e861b7a57ec20301bd2a1e50a838b158d271e33589c68357042c0d54a63a60e12a49f249b5936a1ccc449866f0cd617024e3c9c715f901ae1ba806a948708d400445cf82a20084187843d0df250dca4085cf050e118a2e5c5970c0e172c23149e797e20e1c63e43c5a89a0f14a9282030316163c03f84e093af0dd42b6876a938f0e3444942558ada095423149c3850a52024dac9b5224a2fb24dac6710e662b0c1c3889292df0ed44b749b18766037a4d5c89514c9269e68b867115fd26763a1850092b7137448045538aa6256a2d8c5b1295d25fe05385a903a925d638292908ed708c497b876b0ec91b2636486cb01bd174e3649333093e4902062c6b70d26031415342558ba623e2062c255018925be3948375086125b62ee80de920b241445149658ba61d7239cc75d29321d6a2e8c5d10ba60edc39c4963814e075a29ec1ff0a79257610f80df01ea48f24aac1fb293925263b285d30991005600a8b64928f00545b54941802a298a49ac015126924ce00a957e925b00545a544e1802a1382282c0150a0924ae00a8b40924b005452147cf802a1f3a095c0150255247e00a89aa894f00542534913802a269a487c01512b91d3e00a874e8f5300543d4476b802a1daa359c0150d6510c600a84308a53005429441b5802a06d2480c0152775141e00a850691d30054844428d802a0a32472c01521d9235600a8c4691a700544a34067802a019a004c0150011233e00a8cf29193005493548bd802a233a45cc0151e4d22de00a95828e7b005439e48b3802a2592455c0151f5522a600a958491470054abe46c3802a1b0a423c01511c908be00a822e844f005411347f5802a3c2a3cbc0152ae11e4600a95388e8f00547ec4739802a4c5237bc01528711a7600a94f48d2300543fa460d802a3bba304c015260917ce00a91668b6f0054953456f802a4b0a295c01522c9087e00a821e8a3b00549274513802a4782274c01523c5139600a9184899300548a24485802a421a06fc01501bd118e00a904c806b005401a4411802a410a1eac01519bd0eae30e94d086f716a44bf42578d4a029c16f42558606095c1498254818b47d406284d086970ccc038433d802a1a4c35b80711e4239fc34491e30de60a9a199c0150e524cac8f18758866300bca7042938dea0fec2c291fa84f3185c3638690843300542708463006906ee37f8183802a465206bc5970c0d03562e4875881a7166c8b140c58c3a260a038c6930b6d01be2a294ae80db166c22e869724ea164482b84e3034901ae1da899c80c3172430340278d8e4c32012c3511645005e208864a802b247c00b837b002e15bc00a873880470f942034017802e2354464401784320354011859917aa566c1498061123e0dd42ce93630dee1cd443f882b09d2166c3a18933002e10046019404802f1bdc2748735110a21542fb94050e6a21fc41584c71ffa) (q (ReplayFast.packedGroup 6 0x2a52514c389145128861ca8a20951b151c2a18bce950f0e2c548493b8cde24ea53dc029184a19bc55a4a75893612743a54a4f872a0e1c5274a5f8aba51aa52dcbe70a8e2f2252cc70d0e1e305a51ec43d199a183ca60825293f70634084818a9227134c48949d78aaa4a024cec657281e195422195028dd333c4374419d833a051ca9949998bbe46824b9c387071a30fa4b5c4491672195a495c69f14f6219a47bc8f712d50dc6378837092271554474872701be48142ef853691d341c411792328e17519449546338e1618ca306c60d26a920c61c9838917411a7634e8ac30cc22b1234ec66f0cd231da28dc8310e661a74580851a919f053c18748af840607fc29a45cf8b9e2e841c48b2c8d8b032406380cb045a0f2447446378c6e220c7ff8b2087ab53141ea46c1872e0e2c58f443b8876178a33cc567253119262018c9084a71cac12946338e1a1c3c60c407f80fe2cc41c48ba489eb446c5ee433f867e13d2317c4430cad173e1c38393168d158654e8395142113161ed83dd044212121b7c2010bc509fe2fa91cb0d9a1192136d2e512e50666136827e80530084014896f03320dbc2628385152219c45d244c5952619c45dc436f871a54521a5c05700b60762113c22703b10cce01083330dbd09fea4d863284db0e3452f86710cd232d20ccc34b0051050e1dd86c5265501fe1c98b48805300a4324807f04da0dbc0cc84190ac222bc31781430dfa135c8d28b3902ba09fa1b7c02900fe1a54ac7426d8b3e19e4014407f8c9201fc1b7826d0cd219c45f9839514ea275ca75426d86de19c4324807f0052008413686a3098a2cc42b686c1293d1316014826d0d460dbc32480210ada1b0403f867129d109b62e780290c1e0dbc338807f0c5610041368b27179109b6014936b06de19c403f85cf1a1609b41ba84c5119e0dd464b48cf80fe150c1c68ca0898b0084014860f0c564dac02f840f0ce21c0c46784c5192e1cd443f882b2535173e2e786488fcf1cd443f882b0fce50ac1a0436f80fe0dbc319899900fe0dbc32489d714791b063a18375046e3c8c1ee84e90c0d0dbe0148a5b06dd10e61c38aba86df008401491dd081e10e402f87470e5a183c3248297199a244c1b7822308864f1c9a183090d850dbe2b6872d14b2017c57a8eaa84db19242b6802100524774207805f0e8e183c1368ccd06de244a136d1dd00be1cb4360826c93330e3452f464980fe19244cc89fa8c672a7c3328aa08c5f18bc31986f913392a0e59f8b0294bf297c56b4a7f81b2031c1944a5f8cca2b524fdc07f0c92170433289fa94b71a8c14b45c18b822a824b9c973051529364cc8a3d950e199451e49b385f603fc19449998ce22d7249dc3951429243e06480dd098522b666a8671106b2c9441a45818b021d12431c2290b551926014860f0e5a01fc3818021127622b43518ccd0c561134a18891310c6243c22584c3278e4d0c07e8649021e3aaa456c0290d2a22b249dc499093a4f1a456c60f0e5a4dac3158863083a26649a1407f897601fa414c9b30c651f5e1ba814a8eef3ed42aa85990eee14da283c5470a8633120c9d2e503250dae010860d119218aa08cc419291901fe08c843906d601fc28380288d731ae499645078d360084283891f201e44b415a953b0509141e14b8637294d10e69eb802886db0a2ca9f948486d700a434d836b0832159c526436b80fe0db421c836b0a8e150c67b866915dd10e61b6853f00fe00a425b80210a521a6c381872f02a210e449d841d081e189c3cb8829123e333452d84df0a0e52ac3bbc20329bd10e634d87770c650e462ae843886db24ec014811900fe0084456891f02921f5c39a888510aa100452f836d072251bca964a5f8e6a21fc4159079148a2ebc1c28b9a94b74b6497292df14fd25ce17d82da82930524397855d09be110c29c493b904600a2456c119143d20a6207841d00421a6c38181510aba1ddc32386270f2e218c226943720ba06123bbc1510d3624ec316439199ba19a4571436d99a619a4570436b906a16ec3348387178d04662588118850f0dd41d9814d06d104661ba80290d3601fc143841d06d655944b98021023220a21b5c02106da05244644287804214a434d862b0de6185408c836a80ff00a430782870d36477439694b514b212c4010877700fe089c1c8860d0d832da422193428b77312c2a28c4c872304a475542878e5a1b04143865486c330e45d7407f80520d84ac8807f0b7601e41c888ac94b3111459c9342915b00a4ac88a588723151c1c8877a80f301e464e854319290dbe0a4872d06de2ce457a81888b7700a434d91dd004214a439687030c1e10744568ccd125a564403f8361081e233c26285bb0d4e110c9e348ad80520d8450f477b915a297a1b0c69b23ba107425894b5004214a41ba84bf02960d8413683b3029a2da490e477780521a6c22591dc8b7710042dd8a5b071a2f343bb8bd88b7742843bd887f251216ea52dca5b072a2ef253fc0c914f7517416e43d187320f44a2d4a4d8c26008431586f90c2a14121b6c6fb06d928f65628a138716284a1b5c36b05160c6c1ed49738d362da4a9f959504d90db6379836c82974bc401095950e9e052a1b6c36f12e60db2519c615025525ce5b4955092cb1d3c0c248e388fe3bf21dec729077a25923c8c385071a2e822cac38d165d) (ReplayFast.packedGroup 6 0xe543378a930cde19844448733112617ac137492b91121984335866f14120e1c50a93fb14a21ad4aca826e9227305c44a8c1e921719c456144f3880613ca444c13b27f5219e34980d906062d2236cc5d908c21b62058cb45016120c630e8b5c8e6f1c14593401789ae005a2b2c5650e6d1dde26987769053206c48948258b462b3234ec6a31051089e91082268ba716a44b14559863e24aa28cd2f7129108662ac8218855b0774156413b82764f5c06244e58dea548a13cd2eb14fe019a062c733005201c458b8b110e4a1b1c30b8b230eb609e4345873f222d01c619e80710d6e0c7c18d832311ca0ee43ad87db0dd6176c06243d1949e500a1d9c38b141106461ca8a0a82774f5c09d8191102a0f44335866f09ca0ecc2e044e587a219ac09d88f327ae19bc33095950d6a1a721e8d3d7027620540c88519104a0ecc2df83c98ce244921d9c69902960c7caca911f287e1ad428d83d0832300a428c813b27ae1ccc0c884bb104a19ac49d41918d32289c0c8941707921bbc37586ed162e0c5c27285d305a61a3c29d84650cb200cc8594191944e1bb4118831f10ce498c1e48889056a0ecc0c842d3a5ee168c2e382d2904b14649eb8a4e902b15e423587738d6a5652235ca7708d51a76509869c8a33146409d93d70e66198433788930bd7565435a8a9e89cb0c5c2d182310596547c0ea90a324ee05e427287648793289c34c85a321c6444416d830321460f244c58a008a3304ec9eb8733153a224c33495950d6a2faa09dc02927ae04ec2f5446b9a5619c4587413b827611ac41888150cde1dcc35a86930cae1b7c1cb83930a3228223b9c7330ee5205639984bb0ee70e4c449446b92161dcc35a88151df21a4c59686570976114c59186df0c5e503c28c929916ce428443f895314422094201846a8ee71dcc3358a888ee72a143388b768bd74f5c2f545198d2616743b983230a324d1c242828d0dda30022c8d43b2639156604780930b21141626985590a091ae630886950d1e1ae42fa4af5872e2d9a209c42108262bd2605c5a7003604d40eb4c058b4e51da3ddc7bb289d300e11885a325e93006230868888630ed43948430979341e462f4b43825206122ddc3870b752cae1c38b4289eb13d45e44b2996520e245ce40b181622caa520c4190c3128b62b3850494170e1c50546c194821b02510ca2114592fce110823317852f660fe80de979f06340c481f302b12f3629d92789633165c2c746578d6a3be440a8b230a76195a53bc66f0cd62c6235ec5f524f20aec06e932c85db0adc17645858cda29da21dc6bd087509e6013858504f12f0ea088bb09783127424d875e977b285c56f809b15152c4643c8b1096ff2dfc3368b78977331cc62a854118c12ec636786cd01bd2c165758ce50cda33b2197c057065d064634f819088771c9498694b90eb6194c101843a8da30edc36849bd8e4a1a643638b0513792ebe39286990d8e26f4013875b09420ee42f14b3f959232143368c7a960b2cfc3a24af7862e118a535ca6b19951c66a2c8ce48e2f1c6460d871718591c6638c871b1a09232641a8b0515ee1504575460d91921832535c5411991299e5358a610a82299a5d5c3b90349193622884970c991fee3fd92b8974b12d4aae49c583ae2714a564307860e23a25d0cd0519d6150468e4b9b8d1e1a2436792b8966309fc1f791ca95db2db4661809b14c1190e148864315d9031619e80c516621bcc2684b3793061d623b0c2bb2106036406e86cf166e1d825bac68b0d1a18742324b658bb619ca5aec45f0dc31b3434446d98db21b823a8c75113061a225aac4a30da52d26146868a967f15f43ac45bb8b76150c2a38c5895434f245504b3180e2559c019955c938b01644e240c58d6e03143ac4b2f8d2e4142596c6b50c2e52e2169c2d301bd2c9e2d291628237068c08d49e9aa8650624ecc9d9074a0e8461a49d998020e7c60449c583ae02b406383c28c9b03e4261432b85fe0caa219c3f50866193242dc85b19d9207e88e8d1085b3207c4e289e90a822762099ccbd05b204cc2d78d0c964b12843ac495b9e1a256c01a48b18c2e22c24fec9fd07bd2c861f0874f07b52c7e2ba8cee962b2c5431d863d20452c567ef86391fcd2c0e18282ba8fc33ec478482c31f951f3607582e706221f843c087cd2b0d2c0601d803900012be6074821687ab1be437a83d495eb23243a3930a95df1ca406a4aed86121d6a030c59700c11b8e37184f295d3024404682de95cf2eac1c38c3495c730ec5d84ae18d4655320c8c1910a5646d406f4adb9982151465f4a8d951a2f042a28bc29503016c9df49019e1a240212fca8111b6097c590496d8bbe25b23dcc0a301bd1de607187788a4b1cac292435d81c61ee200ec2470039044e1ae811285db0bb434543a3807a0e8a1afc0eb06bd278e08389e295af124c74248c583ce23123bcc0450ef121160f48844874f00f41d3421b81da364200ec01d04352b562488ea2842b03b410a4a5d8d32403a39ed4110e791dee3bd85470a8a2972569c05d08452b3610f81d2958f0a5c338807e956b48cc2ee88a28b2b16545aa8b2e954331fc3308c788fcf2b1c3378c78867f1f9c311833e8f231e4461f83871769146606385189453094ca5f94c2865f0b441974a1b99c619bc57446c18d8228a450d4a5f89b6297a54bca9b0a8e)))) (q (q (ReplayFast.packedGroup 6 0x3e047a8816113c248d2389c5211ea11b8e5b494be877f0efc2db42b38dda0aca292c69905c2467c05285248d73029417046a18e0641522b0c6a10d72208a2a2c625105e1b8a1bdc56115fe2bc447687130a8a15045868ae506f6075a389cb0b15fe2bc4391885110a6213c41f8881208e1c4ca6586a716121a649208453207e2bec2ce952926fa2c32391caff28de2bc235fc9910d911aae97281568b0316d444b87128aff16244c1452989362bf21a8c35120810e7e5008bee86db4abc0198e7886b3284c599428795125592102cd23040a2e2ca418b32840b2c345c58b7883471c0ca43414d84d609a401a4147960201da08dc77b14cd0456381849710464cb45fd869b10464f5c24b932d138a18440498115028e1cb40a688d30236042408588cd050a08140b8836d06d1054e5358cc282371bd430885290d36046c142956b0345046e0a9811a83471bd425f81a32aea163c0a9828d1681068e25f861110464f5c02f869b03460a141468b49230e44aa0a6c1150d36125c411932d27ae271425f8891028e1bd402f870301260fbc30887971132112c226873d005e091c12485f516921a9c36d867313fe05344d4869b27ae208c3088899092e4cb44e284bf112204540a3809304922d240ed85f50db6091c391872d00be1c0c1f7879708961134221873d10020d64464873100520a1c3ed435981261cf434d89c510464f5c24b932d097e224408a805f0e060fbc3088797028e1cb439186f504922d24339844d048e17d436d8899005e27fc1ac826908961c7c2bf81b7073e3e3414d8f88873f208c308889927ae017c3818497265a024c1f7879715ea262c1cb8a1286b34f5c41182490bea1a9c22686ab0d7e00a452a8a79050e0e7a0a6c72306b207e40f989172a261aaa0a3c82327ae017c38180930c2214a425f869b0dfe24b41238249273a05345a441159046112c2218497265a27140a394690126125c34d93d710464cb41f7814711e2112c84584bf089a1c0c08a81090b021f3a08ac82327ae017c3088703022a092c49682490c221a6c2fa8b490db607cc1ef46ab942e2864507948f1419045612587030dfe04544b1424b84961aaa478c69b1046112c0a3908b27ae271424b932d097e22443088899089a017c049870312ae24b4566869b27ae17d436d82dd11e12b363428a9fa5761b7a4abc82327ae255c30880930d361c0c83482490b162d24102818904420df24abc05f07de1844049869b0e06043401a87cf13fe09242c5953316911afe9eb824704921afc36d85f49123017c96e945d04d20862398cfef1d8240bc81988912021051e25f869b0c22208c9eb8497265a271439e809312ae051c124826916921bd433986c0828f110c9d4844b092e4cb404988d3153e233414281470a6a0814aba873102e2418254fc1a3153d255e83f82471262255a53bc49114ed2a7e4668284952703a403e49c5904622fc77e46bf8d7e0a9414e8fd48d7f3ab414d8e9a873f0e7c35f47db95b22b241cf8b1a8e7b1a6c3ed86b70942208c36f932d0bb61cf246dc0690116122c87c425f84be236c5da825d16a514262d3928d29f2142426c89c4903f04cc19f86e9903e1ba46814a8984de0924a6c882285af548416b85f8950b185c3458a83859209ba1dfc0c9018e0efa53bc0eb05ce3c52491c7a5101a145c2488923272d29ce1989068903f1ba440f447188e2541a528c1f503ee502a527c0d9018e0cb2519c29b1d6126be254917a8c633f7c2488fe48c2b1a8c30a82690c61104637c940d0821140e39785028c2726bc8d242878d364f5c3088193119a0a1c14241458d3622640a286131465289620088228e2316d42f88bf70e21064e1238192944329cc5f8812119cd0bb61768b168b0b161450b4a1582422baa509cb6d02422892505d4e503ad1afe1c38bba8a070cec35f445f94c6178c98343ff88be10341ff44e18a061382500cbf90cbe2fd24e9cad1174e0e5452a45cd8b9a2ccc1c48ba68b9b0e4c2e649c799720e345fc498b97d250045e5420da4ea0acc00589d3041a07f44a045078a0e2b6a0d0c15127ca0ed48569531034256347fa425f8c42097a3c9c6931691149615b8218861f024404682dc85db054421e830f286e136c0d093cb0a49075e34c85a7026252343c9864108361be426c841103ae0bb2459c0a518150b7e0478091011a3c6416f44e189c222ca40ac4b71029258e1be8bce929309d4124916c902b0cfc3998621138d1e6e890884c8d8b0cfc31b44eb880613aca0d42198b3a546c10c433f867e12ec4a9433f867e00842f586211292254c038879b2b2a1b1435386b5051a087493183990a36412c40a49538cde19ac2e0494992920cfe25a85eb045219bc33587330c42254c25b9415099228dc618811d1126286c541833e92a712dc337866b0e661884a7e88928b8f1bd42e34437a12e17aa219c437086513262d486a52156421482c80a7146e0754085895309920f7a4a9d25b05661d5c93a44c981721d743ad81fd05fe13222e8c7650f9d16ee1248f468a3316ec54644a38ba20c5c28c41d78d32075c166868f0d16128c1fd4765806650722e8c23125ee1d9488880610ba11eee60187bb07852526310893b84de04ea495d1bd164621e22f5c5eb096e19ac479465d8c2e1b1c8de843d164619722f5c6210bd60e349ff85eb9256) (ReplayFast.packedGroup 6 0x3f7c0c18f510a2204547f0872d0fe23c244098c2320d607d60e2873c822b3a647ef8fe31ea214441fc80c307de125c21184c3022a10140fa818a8307008402e8017018604241f5846f07de125c0c184c308460454433920487d7030c010815b1f42110c7ef844d1d32112c7f18fe10c9607e491a81af038a0fac7848fe510d21cb424d877d0a16037c2f185e910062e1c0a1857308ae119c261464b9fc2005c0ad8fa108863f7c2268e9908963f8c7c0864b18463c2439681b30a16143408d8fe529da27a2325c0c30042056c7d08f8103ba110c7ef8fe10916113474c80e908963f8c0d783eb1fca126c10080df05c6204428589e90bc617a41dd859d19b2164a1f5c50d07d61db227ec4a901bd13ee40687a50852004409f44f782de3a62255c073031512061a78f0888e711d478444158f0244e21fec1731f410feea048f8087f3120c2378f090e5a3f821f5c7ab0fe10e6e0ae8e9886d3056c7d043338f8a3d4200bc3331fba0da47f083e7002e139c06185671fc604c41a78f09008a11a42038805101620343c388691d3211240ae8fdf140a3d421b7c4491d310da600b80c31bde125c26183691fc613ec94b4369802e030c24b84c30666139c29f929908ca0fec29d80330062007c1f183fd0a023f7c34883690a1614441b78f5086d33f740e78f09008a3f7c29f849701261144466840502de3e8407283ad1fca4e9c41682011f023f6c1b483dd1ea206cc62888c5013a0e6c15e82bb09a10cce00b80c309fa13dc2218fe31fbe11341fc85e5092e130c3498333080a105433983ea882b07dcaa144058daa00847ef80c301be0a341718fe7162a124c8b843338042030c28585110a1a3d447f2820123a654f4146833287f3113474c80170186110c7ef84fd1fc613fc27b84e71fc20fe47f2849b09860cf4202850b0bc22dbca9e44059bde1fc440b8787111a1a1a1fcc3e90a1a0eb43968fa106ae3c221add2730a99005e391835b1fbe120424c80170b4a030c7ee864b25321bd437c84d30e7611242208e992862267401083f920de46647f28cd908090fe601f86f50e76134c37e86f908ce139c7a8879d082a3e8494a83f90efe11cc4038fe107ce101a20ac0c31e7200247f284058eba04cc40a86e886b71c8c7f1846709ce0d6c7d084151fba192c94c83e509a60eb47f284ab0bc6076c10181fd04020da47c08f51020e144409f87a70f5e201c41e8405102a153239ec7c51f010d6e391835b0903120491147318a221cb6880886886b73f8c7ee864b2532134c79c835b02b63f947c08f510a1e27e441c472388ce13f47ee81771d32139c0b987231f410dbe0ad8fa1075a0dbc7f243f989563f8c2d2846709ce37bc01f92950efa1dfc3d288070046101c7ef801107ce0fe44378fe1133a143c3428fe5237a1782391c0e9007e111c03b8fdf0efe201c0114687a3de3f4a33fc2c1058a3f2c5448fb08c5705bc7d045d1a00217422c3c89d1f0114be91a8f508a4f37bc3a244c1820e05747a843f1836615cc0d38f8081f31e0443440c982d63d42061c0ff01ea03e47e98f091d32030c152884c81871dfc3c580f91d3203f47d080f51e1203fc7e980c901863ccc0dc939324920d747d882bd25723f2a061c0c307e112e69d38f80858f0b040d2c6851f95030e163877f0f16030c7f380f91d3203f47d080f51e1203fc7e980c70d0a3f2c1ae81af03663e044fd81a487e31dfc3c580f91d3203d478480ff1fa63f841f88fdf0886544c7ee8469247e3dec02182bd058218847d88a811f950fc61638fe30efa20340618fe701f23a6403180f51e12021407e8fa101fe3f4c063848b0fe23b3c10d850b0a1a18d47ed8fe523861d5c260953c866317bc7f242c781fa3e840618fe70412038407f8fd301ea3c241638f330f061f0c0638331041e06bc0d98365a53a3e02198c0ff1fa603f41e78fa0858f1dfc3c582c7249108260f181e103be3f947ed8f510a4239ea061c0f91d3203d4784803901c201dc1048fdf0926030c7f280ff1fa60bac07c8e9900c603d4784808501fa3e84070877d0662215c0ee8f80841308242238fe2818703f47d081e301ea3c2407c8e99092a03fc7e980c31fba018c99487812485082607f8fd305d603e474c806301ea3c2401c808501fa3e8407092950efa08247f2849503c6215a104c0e101fe03e407a8f0901fa3e840618fdd1d3200e494a82090efe1e2c7e983311f0206cc3bc835d013a0de47f08fcb057a3ccc02d86870cfe18ac9df43318efe1e2c3be80c31fba03fc7e982eb01f23a6403180f51e1200e404280fd1f420384198821b10ae3f6c0ef8f5102224eb42348fe1035b16240d643318926123c7ef8fe109724c6a104c7850fca1dfc3c587811fa60bac74c806313d63ec49c980430fa20b147998469035e06cc1888fe11f0208240859329274e12547f240c381fe3f4c17580f91d32018c07a8f090072021407e8fa101c237bc2218fdf09261c8c94a877d0efe1e14406821b10ae1e2c3f28fdb03c607740ef8fe51f023d440618fb10fa20b1410489eb0621030e07c80fd031a044406183310a1614bc293842907c61f3a198c11101f203f406380c3279e044c1b288d507e2093483489470b0e0cc2391c4431fbe124c07f8fd305d603e474c80f51e1200e404280e10e460a9445a472381fa3e8407a81dd03be)) (q (ReplayFast.packedGroup 6 0x17e47d88fcb1fca012c11f8839101e13043b34115857a17b46f78fd301da08443e090f70f8e20e47f282d70bf23ec4167804b1f963d8c11f91b2813f003478481c91f4207147c081dd035e000c221809f0153113474c409f8bda03a410887c10f861e0404f87e31f61027e8a184831bde266c16682d71fa63f2c31888c0801b04547c080a91f42027c74c800d1fba000c09f814188963f8a09fc08f01c606bc2f680c310d21dfc3c1878b0f8608443b681e11fca3f6c24d87a909d204a67e5835d1fa5045605480950006168ca1e40a98456000a04fc00d008b11347ee400d801a038c072862b1d310036001800d1fc601147a88177035e17b474c86051f42156c04bc4150f81011609f800d801a3d44022839b009f3e0400185ed10d21e0c3e187cb06d101160068f51021206bc0fc81c11f4201142348fe102ba3a640c78fe50b120f0a022c045002e0e6a006c00d0a22143c7ef8fe5009e000a032c22b1f41013e02281af0892180474c8fa110ee0e3c79a400d800614fc3b58045035e013c409878f001a027c7ef846708d23f8429d857300ca3e040f2814080cb06bc98d81c11fca3e840c7836e809f06bc00185ed20d61f0c3e2855b1f0207047d0400d87ca01142f6883908521fc47f280bd09263f843008fe71f4248c415e887b058e3f4a001cdef000611c4006401790d2038c8ff400d8006025c7848065022a005c0068fa10382072c0b9816f092e030c26190611fc637bc8f78f811d321144a8988690a7623243be850b253e14b43d28332801b000c24b80c30986025c7848065035e04547ee80a91fbe0f940068fe302ee3a6443488770efa0af44068b891fce1b6c33f8fd2801b04547ee800300ca125c06184c3012e02a47ef83e500d23c240728045010a06bc29f845120c205747a8851103be003481485350a721c9c9da8f81020e1f1462891bb0f4e1ebc3c58817013a2e2415581a51fcd003600b815d1ea2077c7ef8511009e04547ee83e500d2025c78480e5008a02140328003012637bc4648129014205848dd81071f0206a40e3800d0d0d058611d825b0c1a09cc7d840a9840e06bc22384490a763f8c74c859d031e3f9498d81d481432a344c540978006125c05440658006030c0328475069d019600181151fba3c240328e9902ee11247ef816f1f42039404b8fb10c46028425b94b320c222240de8a7081433ec431183e51e12011424b80c30986119c2048805101220343c68b8901423f9c34287e0812f019474c80c3002e11247ef81771fc605747a88511009e000c24b8093022a37bc04b84c302c2069c45690611a1219b43338d0128622e820d3d061119105869749369292a0bb458b87ed07aa240204bc0651d3211247ef81771fc6030c00b815d1ea2144408a8fdd07ca000c24b80930daa12dc8308097119240a429a85390e4e4ed47c087c50f5a1ebc3f2881717123f9c28986db1fb63f4c445862a812f019474c84491fbe05dc7f1815d1ea214440b78fa102c23f4c36d809712d62c547f2853504c905860328e9902ba3d440b78fa11e12039422481771fc6025c006c1df1fbe14447f28631124617bc00687bd061a085a04bc0651d3205bc7d0817720c211247ef8fe3002e05747a885111e12000c24b811510464ea4202851b137607f43318f81036629c2032cf090006125c08a8fdd012e069c03281150006125c00b80c302c234bc95a41a782163e04434877d0f4a04247a887c50a1620340398003022a3f74a898911034e34bc36d86dd1fce2a142598a2b1fbd069e0018497002e030c0b0c4c308ce254415e8646812f01cc00b80972546244204bc003092e04547ee80172546019678488690efe1e2c0618fb10c46019423384b712a2010c15e87e11fa629fc2f940658986222436a80968007000c032813f82c23f8a032c00302ba045429f84510932019478480a980aa121c0e7852680cb0084001815d022a14fc2288e991fba3f841f3877910d2038c234877d12a24d4c40182bd0c42188c7d8805b02b64efc7d08fcb03660b042168f811fa63f9c0fc82ff10e1000e7a88fe1022a3f740328fe300060154027805b1e123a647d889110c463dea032c1151fba05dc2238e991fbe122c032872d0fe2276c78488132a26244483581f5015101962238fdf091605dc74c8065011604547ee850b0a2e3f9409f81af07fa060e24d803f1fbe008403280c301d2077c79a91391eca1df458a87b110ae39ec1718fdb01be0e740fe92ab1f0104fe24d84471fbe122c08a8fdd02ee3a6401f83e70116030c1f5877d101a200c7678b151cf63f6c0b98fa104363f4c36d82810985000e0108f51022a005c29f80030a16143c2888fe51fbe126c224813f031614748f694350da2184a09fce990a7e3f8408a8fdd035e1de478481c90315000e7a88fe1022a3f740c184491fbe1fc440788130f1641ac3e28f81000606bc0e081c51f423c2402280e52711000e2248fdf0fe2204c83587c51f0204547ee816f1f42077c09f8003034e119c23492371e11069e3f888131076203c40381151fba0f9c4e784090ae617ac0d3854f03fa0cc20c1cf511fc204547ee80171d3200fc0c183eb0efa1e943e283fa87d73a6403d88692a2624440548f08830704547ee803f035e1de478481c9038a3e847c08b932529045600b805d089611342218fe31d32) (q (ReplayFast.packedGroup 6 0xec06184431fbe18c42868ad70b7a3f9c0f791991fb5014e74c81012a262444221832f1fbe3c2402981151f0104062f68fe300063ccc01d8fdd16c213b403b87831076154425d88230ce2286a008c0a90042000c79980410186038c00b886910ee119c3be877f0f060af440690c10f8605dc7e980111f024e04273890d0202127403386db06564b440ed83cb044a083c7d04101a57617d2008cfd3057a00840018f33020206547f385f508863f7c5c483e3002249bc4f741958186127436d82ff06564b4449a83cb0bda084c7d041019fa60af402f80031e664efc12486290c4e48240018f330202040c3fa8f510d1207e40334177857a017c160912b1f9505ce04980031e660104434801708ce14ec2bf857301923e020b7c0031e66142c29193711ea103260018f33036e04143be877f0f621e2c06481968253000c7998f81036e3a64071803b00c6041404380c31fba0de47f18497088e18142618fdf07ca21dc434877d0efe20343d887630f162e2411d80c91fce065434082ab119a0aec7e540c980063ccc0db80c303d2079c7f28fdb094218242b7812880ab119c229846f08ea05bc7ee8f090f1a1e3c3c5808501ca43a43e180c91f02112402a40c980063ccc29f81050f960ab4a4887c5019101560018f3300aa07f42c486510a161484ac48f5080ab3f7c03480031e66030c7f2863103c601543ca955705c63d440fc88e4813f027c2278e98813f05cc7ef80031e6603a40bb877d0f0620343e1809f035e06e4784863f0b123f94491852e813f125c061844b1fba069426184b31fce1b6c10481611fa62394073809e834b17b42fe821103c63f920bbc0e900062aa4799417380063ccc2278e99007603a42138fdf089e3a6407480031e6600ec7c081dd036214fc2298211089601dc44e8fdd0efa1e04a48880d0f4a001c3e291d91ea20804318413f80063ccc0d881051fc604fc8d780451d3105be0018f3308ce11d49c78f08800f030c472849700063ccc3da9197000e3f4c2f982fd0c89001e0018f33020a07743da81970ae6030c47281611fce03b4108816f1fc6001c2238fde800f077404380690926001a0b7c5ed0bca3f740018f33020a125c08891af0bde1e7c7f2880d0bc641bc2858fdf092647620b0c2ff06163f4c0738fda827f000c79980e906f23f742f28573113904de2b985e48223081c001853f030d039e076917680a7125c2f6809300063ccc0618041026e3e8430281f1126a0b8c02980b303de07b47ed8f51060600242b781111f963f4c16080e71b4e0272073cfcb1fc6000c3c6878921ee441c41c8fdd07de1794237928d0bea2e344f78fb080a73f8c04284970126000c061813f01c6039c74c8fd300ce17cc2b78fe71fb61d2456a8fdd07de1794237928d0bea014a09fc50d092201a487c947d21ee15cc41c85e51fb904de042849100d2000c79980c303c603940dc90cf04220b8c3e088e521d207e47a885172aad04560018f330082021424880690bda04140f481b702163f8c3028fa101ca1f2c91890cf0f7e0af417187b3032e465c2b982a92aba0f147e5410b80063ccc08284910a1a21142b985e51fba042641c94cd235d01762e28b1908821bd432a40558a1a145c0648fe2804705f474c400da8ba2222001c0231fbe01747ee800d0006112474c803f07d5000e061800d000612d41a78f090f061f0c02a8f510bda056c7d087cb246a3e0202ac05d1fba01547f1800d000617b4061810902163e0408a8e99007e0fac3be87830f4a1f0c52b8fe5096a18041a78fa10f963c2208ac023021f11247ef41098272008c7ef810906de01542554109800604243008fe4821304247c080551fc6000c2f6850f14ae1ebc835883d0f06152c27384f7001a21a45798f08821348ac02a813900463f7c224818a809f00fc94a402380ba01547f1800d000617b402784e70b3e140408780231ea2144477b8837101a1e9449187f10f8a3f9425c8fe08047000c027805d00aa4a642738fdd001a17b4061815b285e3e847c0815d1d3200fc07480770efe1e0c40387c300461f2c2338480809f013c25a8002809f01547f1805d1fba0034061834f1e12013c7f0846902123d440ae8e990ef221a4396877d0a1a200c0ad8fe508ae3e8410083f08213013c7f0848b018600341a78f0900ba3f7423480551fc614448ec89cf102615cc83587c503563e02027c0c3001a0d3c784842500aa3f8c00185ed009e3d4428881090c6218047d08115236e3e0208ac95f0f95013e02a8fe300ba3f74006815d1d3221a43be880d10723f943aa804e8213003402a8fe300ba3f7400185ed0a224764409906b10761f142a78f811112042c951409f83f63f6a02ec0551fc6003400185ed08863f7c6118f0900ba3f842268e9910d21cb43c1850d0a221f0c7f28f510c0208047d087cb06c9017602a844d1d3200346118f0908863f7c02e8fe310d21df43c187a50f8620ec04f84e7026e04240858f511f0214443e2409f80aa3f8c00680030bda3bdc2a58f510a1a04240ad8fe5274e3e043e58fa0812f308c78440558ada000a006c09f1fba003478481c91f4207147c081dd000606bc2f680551d3203a404b821080ab11240018fdf096a027c7ee83e502ee3f8c034800d1e1207247d081c51f0207740438055035e000c0618def015a04548d182d1258e) (ReplayFast.packedGroup 6 0xc79984ed009243e43ca925d0f46202487987bd080e119c2348f09009a48dc7f481af057a039c8d78fd3001e4b1c3db8fca810b018c07490b7009d00460188207000606340018f3300623f8c0088fdd09da3f940038fe1018602147f390670a263c240478469239202560828f80810b000c79980111fba01247f282030186126c2db8fcb040e001c7f082f1010a13a4047808d1f02074448b8f09113611a43ba40859fa63f2c1788fdd0dae043c259863913c9004605480e900063ccc01d8fe50406030c24d85b7252a1dfc3c580851e1206e404e80110fc102163bf90c10efa441c0018f330076080c061849b0b6e3f2c04691431846144c29482bd035e3f9c17187b70562003c3fc40559116086c3ef40319fca111c7ef80071fc2000c799844b0062142c29087f1012a3d42018c0071fc2111c7ef848b00d2022c0018f3301863f7424d844f1d3203a47b2913900422c543be820910ae0b8c06f81fd04023e047a881b10305008e5ea85e0800f001c22380851e12008c7d080031e6606e40188fdd0092001c04f846700aa005c74c4085815a021204ad06d2b1102160118fa1000e111c04f402380063ccc0188fdd0092001c06180231e12125c23a8605088e130c7ef844f00d23a6404280d905c603247f3940f162a12cc249893d1eca02cc04a40c981260a3204ace9921ee205c87c878701d601ec7e9832f122102160038497088e3f7c0188fdd0126000c79980c3036a211c8c18fe50c623e047a88517020a014c9cb4023800e05f4011809500623f740038e9901c6021428f8fe5140e05ba042ce990a1600c47ee800700063ccc7ef81470efa20343d291d9017a18c4aab87128047000c00380311e66008c7c081b702fa3a647ee80490126005c43b8467057a04a2011c085000e000c79981671ea2040c1058fe503da211c17180c91fbe18c428b802318c903262238006815f4e5c28b80538f5e205c8ec40318896001e02980af000e11147ee4007820206bc05783f5093e00c47c080071fca07a40018f33020a03247848fe3235e1e7c3d881970ae611d4232410181923c24029804d01864e7a057c0c91e12014c02680c3273e001c7f28fe31fbe014c0018f3300623e0408281af02120112029c0071fca00c47c080c91e123f8c22980c31bde3a6402980eb01d23f4c7d0849708ea04041978fdf015e06bc0e6810b23de30aa057c50d00063ccc61188891fba13b41ad8838800f001c0648472815b11f423d8526800f12840018f3300623e0408280c91e123f8c06181151fba001c05780ad1fd206bc00f8e99235e0de4232879f016615cc8e0400780063ccc08a8fdd009212840188f81020a021c0648f0901860af4003801f009a015c2328e991f6215cc031889d1f4206d417182b51f9608fc15787d90f021da403b83e502023f7a003c1151fba032478480c3015606bc0038fa1039a049a003c0031e663f8c0188f81020a46bc3d1800704020442093cdef252104560648f09018637bc96e88bf252100c60648f091bde11d408a8583006206bc94893cc806304542c580c91e1200c47f284751fc6049c33981f1246e308c7d08e99031e3f72093c1150b06000c94680c301923c2423a8fe31e66239409393cd184651747ee888909da54a45304127822a032478480311fca11d47f1809308a6070ca8d8fa103c6049c09b8e9901d2014a09bc2e3009a3fa401a82bd056a08ec5578fcb055e54440b041278bde000c79983e307de0fd47ee8fdf09da14341d7411581923c240188fe508ea125c7f180031e6618fc997853b08ca070c7ee8fdf07c62d647d0403188ea16240fe857f00620f0a064cfe300063ccc02080c91f4203940dc81771fca125c08a8f810b1217947ee84ed035a3d440818127239217b423393b503521c9c4be411581923e840bb8fe500063ccc0dc8fe30222080400387a3027d001e3e0800681933f8c04980031e66065474c80e310d204547c081b706f2032409b8fdc822b065474c8fe302e63f7c434878310761dfc403877d101a114c08a8fe500063ccc2c485e51e723f7428584ed07ca06949e8417388a6065408a8fe51d32000c0b98f810b121804837818882e70fd40018f33036e05ca0cac449008a3f8c0b18f511fbe0f940018f3309da040c288819523b24f4405e95570f4e1ebc403883d034b102c330854c832b203c86081bf235d05de229811500063ccc7f180e503c606e42f78211089a1f047ee90f71072043a08ace9901c6014a080cfe300063ccc23a853b251a110c2248fdd10463a6427680eb1fa60cbc7d889110c462b92011c0e30045014e0298fe080bb000c79981f303f2161c7d040538b5a3f8c0018f331d3200ec061849700a6017426180770efa1e0c40687a5103220ec43a8f510202110c7ef86310a1a101421781db03fe2c544088fdb0d0a0bba080c4970186130c7f180031e663f7469784ed10723f7c29d928d031a1b5404980c323060b8c35d8fe7092a1ab431a8a2b0a16146c2a6405d9bde11c2029c0031e663a6401d805308ce11d478481bf002d014e2f684970b5a3f8c04980031e663a6401d80c300a601d43be8783101a1e94421883b10ea3d440808fdd09da20e42a585511fbe142c29d83f5145615cc30b8029170e3e0402e87a10d92088c7d041018bda3f8c74c85e50ae616b404980031e66))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a04ed0b122564f6a04bd4e511e502568228029171d023e48e896e810b00ac0488019012609d434c868e80ef4de41cf406981d62e3401e914080cf1a6437040658b42168c444405d96fe2a2a026c58514e1011694585c28063172406a830b0eb9006e0e885aa802f2ad48d04011889a208a006c9bb10e63e8a003ca331d41000e006804500363f8c0018f33002e3a6401d800d00223e840038fe11bde0f9c276849907463ec4018877f10d201ec1f58f092a26015c1f9832f0c06121a018c0031e66006c7f184ed002e3a640038fe107ce00ec1d18fb100223e8406188072182101c23384691e1251740d781c3012a46ba00dc4470019005e224800d80223e8401881631d32000c799803b001a06bc00b80071fc23f7c1f4806900223e840458def0e5a1fc41d48f09102e43040e187871f0201ec554810501d61d9c0928fd304b60fcc7d880572345003600b80111f4200c40038fe11fbe0fa40018f330186058c74c816700763f8c3968f090fe20ea46118813100e3f7441d865b09da119c006854c802f00447d0803103e63f7c00180c30a16005c0268fe30a1a3f9402e82391e7254f4946905f05b2046c4b780111f4207cc00380031e66030c7308159170e006c7c09259036e02ac784405d9fbe01347f1850d1fca00443008fa0809b00447d081670061005e0088fa10062059c0088fa10452142c7ef80111f4200c40f98007002e39845c3804d0b3a164a026cfe30a1a3f9428580111e723e8200bc0111f4200c40f9850b009a3f7c7f1850d1fca017474c801719b20194784808d2a7a0eec28e406580223e840038fe11fbe0fa424588691e721df42b9880308b5005e7ef8fe30a1a3f940268e9900063ccc01d81af0a1600447d0803103e6030c0328f09002e126c79c953d08ce1674abc84c302861472032c0111f423f7c7f1850d1fca142c00381c30bf6164c79c405d80220192026c0111f42058c018cfdf00223e847a8804d006214440be8fe2806300c40038fe11fbe1fc40038fe107d2122c9cd880e809b3d447ef80071fc2000c7998e990076013402e87f0809b019c74c80311ea23f7c28585170a223f947f18fdf00223e840038fe11e7201342b9848308ae3c2407c881c80cf000c7998e99007600c47a88103000e3f847ef83e9091600447d08fdd015e01247f2850b1e7215cc22b881d21ee1e044048ecf00f6198c204404d80223e842ff81f71fbe001c7f080c309363ce4a9e84c30ae6115c010881d045e43dc58a8ece8063000c7998f510206001c7f08fdf091600447d080c308ce00c47ee84691e12013474c80af1fca07dc24d860109860124285833d2a79012602491d900bb204c40b906b0f0e2e54aab404d80063ccc08180071fc2122c0088fa1009a48dc078817d035e3e047f181e50a2246bc27d879e80633d447ef80311e1202a40038fe108961cc47f140319ea2001c7f08fdf091600447d080031e6637bc61181c31f0207940188fd3089a3a6401d80eb0282144403b84fb0ef900c6611805923460fca008c01103c6001c7f080031e6600c47ee804900ba019c22784471d323f7c07480770f02236a033cfe3000e3f8404580311fba004424681e300ba021474c80031e6613b41f38449075a3f7a02ec011013a017474c8449089e3f7c2868fe280bb02d417180031e6600c47ee8049000e3f84008848d011e01dc3be809f1fbe3d944918f51012e01747e9802100ce2c5204fc0031e66030c22384991fc621d40108f5101be01760038fe103f223ec02e409d816a027474c80031e6600c47ee8049000e3f84008848d00ee1df43c1880d107647647ef84471fc617bc899409d800e3f840188fdd07ce00440018f330892113c7ef8b591fc5025e06182e905ca0bac7ed8fcb1fce02448cc408fa0d61e0c05a803122723f72018c141006200440f180031e6617bc054803b252a43fc9ef403180063ccc0d781b9012d00460038fe10022122c7ef8031008b110c7ee40319fca00c40038fe10022123c7f38fe300063ccc0228e9900764a543c187c30efe201c3be9107017a122406184ed07ce101c233846908aa3c2444e808d1f0207f44a080df00ce3f2c0b08fd3035e2e34a2e8fb0808b001c7f080110916043a008c0451fce00447ed81e100623f8c7f280071fc2022c0018f330186027474c803b01d24a54047877f0f060ba4177878b0f863f4c4a080ad03fa3c247c082cb03620de48a18fdc813b01147f380111fb600c47f282070006030c064809f013a0bbc059894081933f940188207000603940768f091fa6023403380b38402061a04ec0451fce00447ed81e100623f8c0038fe10116000c79980c321f21e5442b88090f161ef40568f09009a02740d780ab08ce11242268fdf0cb63f7204ec1e1000e3f8404587950f16215c3de80ad1e1243e440480e71fa6113404e8fdc815b07840018f3303724924073820f057a3f4c1e5887a811f018c047404580223f6c17b81e1000e3f8404580031e66011474c8063007603a4047d0b72529011602280111fb60bdc0f080071fc2022c0428e99011e027e034810e811f001c7f0808b00623f8c0088fdb03c20bdc0428e99011e03940768f091fa60274402880d0966043a04ec0071fc20f9c0018f3309da012420584070c46119c1978fb0811f001c7f0808b03c20bdc0428e9907ce) (ReplayFast.packedGroup 6 0x223c0ac80fb8e1a03ec2a190a8808f19840238b2d12a5011e21b81ab0292052c0238403071a2f1a023c6210af2042c023866f1565011e49e94a5071a2f1c2a38b7d0cde428438a887f10fa216441587ef09d613bc02386e7099a132c83d89df267208f43b841ab8bd6425c0a5833f035619843358cb7165a32ea0d5c33f1732052419f8661035632a4596866b195506ae20186610e120cfc2a3866f0cd6428443f887d10b220ac82387ef09d613bc3738ab9035630345968c0e835706ac2dc88dc83570e943a6834705ea475499c4149867e052c40a8149034232446468b4f181200346448547214221f48238c3513b22374abd85ad1916297c3308c8e834320541c681aa82ab1674292834b0431052e19f815502960cfc40a81a1035a19843358cb4835b0cfc40a81a1071a54120d5c385172d068635b881b11fa0be44cc83bf16e9055619f814b0d3219842ca414b8cba1a6431b4149812e220a09ac375034104b6829815681a30ec44d840cf9672000a041c0910126033c068808281e300cc139402f803204d2016d12f05c10036269812d0cf2275c3b790970aaa476c017803302aa2cb40789091005a24942828435029605240d5831906424f84295882906fa09cc4578889001906ae09689d723b619e4019815501e200b44928505299e3ed40d58685039e463a0d5d1db025a19e4019815516823ed20a4c12d13ae476c33c803302aa03c401689250a0a533c7da8743063e2dac3428b40806700cc0a44155825a134c3b78fb5026a141409685530aaa476c21a89d709a61dbc7da8135124a1934a6741358056504409a412da12e04b49fd41498d32187c0a4412d88321554a49840d09a61dbc84b91db12ea1664096869904e609340a4c2b7026d04d63a1808584e62ba2017c135005e0cec19c8085012600d41fa884a810b0214382814909fe4a420a4c699005e1bec3478091026a0ce419d94cf006904d68ed8085026a05242ab949327f50526042805b026a04b2042c085017e134c141814900be222497789d2829300bc042801f00320ce428241378d1626dc3474085805e0ce419d8699010a2ba401a89d707da212a096c88913a5021601786fb025a5044042412d93ae00bc19c833b082609ca017c12d2616184430f86990e5e134c38289d7212e00bc20d827315d206ea096c72f261604b430e86110c3e1a6426987050ba22ba4095412da616184430f88b10d321cbc0aa8149025a06ac39783b5026d04b609693fa83570dcc7fd826c805f4fec2ae84df02aa4be40d583b1005e0a2c1ba850283570ceca5d4145883a103c3a38703087a183c0a2895a802f032c39388b9002e1b3c4b641a7a24e0f820d2c1f709f9065e1238adc832b098420183410fd21fac42e8544831b0e1c62e41878d46137426f814d0d7200d20c1c9ef234905f63538c0682ef0dec58741738a260f7a03cc38d00f105be42d88e112cd058e59d833f1679032e06580d10d9a005a0b0c45d004649d20acc38d152901a614f806881cf0784073414b89ae0ffa0a3c8210f25049e06d8126800b03d400241458c36270a0a1c6330e2d050603f8bf8827f1bcc3a841378aa61dda094c61d0865049e06e8a74824b0a643e640b381664f5a08ac115063e12fc25b8127287e0492093d5950296221c8cc83d31046238c2268125123e112c5a14125863e565434e826b093a33344438559060a037c3428221250e498c2d585290f52107a08ac88702890446058810f870e0072058c10f17d202c45d9811117ce0c7c0928115067e24c45f141259536043c5f4866917c904560588bb302221f5c5f34111821e2fa43388a9a821f2e8c5d9410b870a0072084c40f23b904163088695003e1084a06827f0c324ae45cd80dd08c9040634987030c220a1c9a3856081ab50ec1d54061836a1abc4d7401d821200740858c70803b040406a8c7300c231b400e95912a8d007608080d518e60184636947b0802260445b8c750c1e50c408784e7126e3164514801d29610186087806082032b046378b9f020a0402087c0290211042e3388ac0821303546394105871a2e8c61e41018cd231ca030cb9f067e018206acba3173e01861c68c3c806300c42b68060806300c44e68aef0b920ef4453859704562d54521409581c64aa45554031914e1724018875d0ebe1bd44e881f1046a2ec2018c8a70e9e00c406a86f513a22e1406a86f30062301c31b40318062025411886c0812b025401885c902021d7c25e8904820312f40808095006224141ef4101806203e636d8278812b00c42e493070b2e037406580db092e12b45e0849d012a1b4a018c5970b92040407c81050b1a229c94886eb006203543598685063a03d48c740f98202172498388a70946067c07c83b702122574454817921c504262cb85c714e9041637a84e317561d72080c59713a21bbc94840f9a2222f0445440f18c222262072c4191045032658186bc81872c8c85a82da816b558c31640b38d262a7c2fa40afaad224c2056cb1d151e29f41318ab081572cd45878b7b04ba2fc2054c2051bb502563a587bb0dea0b4a03fc8410d2a1c0c054807f14b6210404f809510fe20ac51284f48153543c479409f813e1674479409f9232210204bc029067d01fe479809717da169c943807e812f169c04b8705013e188409d929104dd027e04b893f03ae)) (q (ReplayFast.packedGroup 6 0x1a6409a81b707be132445486cd10621d6c09f875e826b08a403640d385a204ea05bd2b50275023e035806d82b201b40ac80d3096a1a5c1e383b50016117c1ba808f016d034e0e7815880db157409a400b8016034c0d4806d0d4a023a036c1a900da002c0e7c889200225ba0d4c00b067e01b41e840d380da1b02063c1b7115101b62ce806d0bb6176406980c702ab1a6485580b91762228c3ad40c780da031c005893a81a701b4063800b01a61a6449d40d380da08b400580c701a60f7c3ab859d0baa00c49a386ed0d1206a451a893a81a70c7449d40c78b3a176c2ec85d50062034c8b186cf0376219406f80ff291501b60e781e7018e01b400581cf03ca079c49d822d018e3df434c88a9014600b40aa41e783ca3df445188b90ebe1bd45b28bb083cb118427286b0839f4c1c19f800b07a102d61ba806b0d824a1c017843080171a54381882327ae189c0e7859b20c602d400541cf8d2a01c40148703268e24ac52640b58c2202d40e741e197e60f7a0cecba30c6e18440ee94d7097653b484886a3132604542f083c128222334142819d123d077608a93fa81cf25dc93680e683af1b7c3ad84e90eb1074623f8822822b12ec08a418d831a2f4a06bc5df0a7a41c2003c0d7000d039e4bb80df045e1b7c17e875a8183078417480e70f8603020e7d12b27ad07361ba8636839750b483c41c784d64f5a0a2c14523b9021e361959480ab021c02a41c5810e0d7a0e1c0871169070604387668183021c06041bf810e215a0dec0872171015e02b8e20837712a43ab8012837306c44f140d38566034a0cac40304c2065437286e70c4a217c27941b7a0020b7a07cccb30c92326205bca7f07b1024e13d8093016d026604c8b28816f02f405b84b700e102f65ee838718cd02ce35b80b2816f510ca20409384f602dc0498671157d02de13d94d718d2024e1c3809281330e4c5954093a9ae2f7c3388a98812311b46c1407380e60b0c1628dfc80e7375c1608dd880af11b46be4041857a0e3c04980bd01f20104248848d00ae111c0b68685201a0af48018099057e06f47df405782da111c80f4041891a01cc24881bb016e40940db90150912015c0488f13037e3ea402081b8836f06dc76541bf83e622aa048c67d060a1a0c04880f5094e460c0fc8fa91f2a44b47e3829f229206e60af8f3a80af0af48e5900905820afc7898fc700ae548434b8948816f02dc15e81b91c2e0a943428e070faa0b046f281bd1ad506e6248848d03760af4342867b03723be42218823038606fa0dcc489092212340dd86810cf61a142d6844307ee28ac411946d03721aec0e081c388ea2124179853a83830af40dfc26f1e0506e651585310dfe053c47280f504963c0a06bc2a5175102f6049838f092a0af406b81bf20320a9424a902b0b5a12340e080bd02ca057c7d68f3f008200ec78b81b9225106fe24a8491088e05b481140d7892a124404981c3092a124404985ad091a07040df8489057a111c81581c5064e0f5c238853b01ae4b420e2c495092206fc22384710a7615cc94b85831f3205940af8fad113a3cfa0e1d02302da40e20e0d03b02da409a0dfce47088e38f2049c491092a024c7b684471ee9024e24680931ede16b42238b4c8127124415e8093037e03e47af40938126122415e81c31456111c0e38f61038207120e3c87b0db603fc00b905a83830af40e041c3816e0af431a864f038600ec2238f57038e01d43be90d70f9207120e3c29d054a03e47a741c3857a111c78d8fc11de6070c7b082c1038b1a147ae41c3857a03e20e0c2c1057e3bcc0de8f4c837f06fc3428f5a837f0af416082bf1de23d2c0dec057035906ee81a901303763c441608685200d06ee15e81ad00ae1a147e282bf200d06e60d78004836f0d5444f404183c606e489a8041071e44a20d9d13d00f906ae1dc92910d320c7401788a31762301c34686f3164906861c38bb882b30cfc1e841498ebe1a5493c857d0e89042e38e89d2813f2854551409b89362f62045cbbf1476026c599408781160684043408b871a021e0a4810b012e027c043808b021606cc0ac893d0cd223aa0acc4b70cad027e0ac81aa810f042c014810b010e056404f85c10cd224f4307808b12c241144118695082e106420789c1026e150c591825313a9027e04f808b021619a449e947b0052105c32b4159821619c404fc8cb070e235a045c10b0366022c3878915070e252a045c10b011606cc0a4833f010e19c439a88eb0e061a5407288df0a8e0bcc473408b8216022c9f9809e81170524085808b0b363bf40d9833f02b1022e0858029036e0524085833f11d61a6c38193470116232a0dbc10b029204ec334893d0ee63be435a861704de414c3179354810f05240438159012e042a0d5c10b0e66263c1c3814081170e54450408790fe021c04583870355022e48383931235021e45286a3107e021c045911f15c206dc1c389710af625ea0dbc0870116249c2bd892e836700a408541ab8712240a085c10b035506b623a928e83574fb449081a1870a246a0acc985070e24e20a5c203117905264b483871241042e5d18943070e2652041c887010503ee26c84d509ae00cc4598034808f042c0a48047102a0cfc573833f01f62eb20a4c1490bd5011e19f804706c2042e2f5810b0293205436292fd03ad042e02381a10cde) (q (ReplayFast.packedGroup 6 0x196375809d015a12c403888ff129a0192056c09d011d01c61ba8071063a22a40689424813b1c0c056809d016700a402389a6813b0274056c7030159027601a87050e0600a402380310e02224c04e893b079205da04ec705006200a44688703008e1c2c37686ef041a0274a5740ad817612dc49d404d8e061c04026408f8e021c0c04788928157098c61040a38e061c0405140a98e061c040428e1a814704cc02386e8813b1c0c380881e811f0e1c59f40718e061c0413780a8806b01c4047803513660272038c0710aba209a038c07113da00d437788cf1151027637694b0811f01c419189ed06361bb401a843f01be1bbc467408590e6011c484407180e2021405d873f0dda2722042c0790e020df4381870504de376c102825f015a00c4a5080ab0742386a03ccb4b149d01c6378807105fa0beca554071a85202eca314035806a019e3818701162d01863818a82806b1bb441080610dda1cfc033803500e255ac6d4407181ba126c43893b2806b01840ae816b00ce018401a850b0dd61bc438086ef089214cc24d84e9090a52ac1be805680cf018405d90cd029e019c06d84c5040611249d9406780c2053c37586ef03024452030c061006a019638180bb04de1c0436d84b7127626ec1028dd50c7637a2030c061006a02ec381870104de0df44c680031bb60a54097406181761bc401a94ab05fa42941ba9462806b02ec030855d0069018617d86eb0dde272c07b802b051e0c940a890ad0722034201ac2fb01760a3c0e686f1137e483c93d4031806a00c4014804700161e440308ae100cd0186038802900ce1a840198065051221e40058061033101c60188029008e002c3c840658d9e0184018890f00ce1a8455782b504ae09cc95a805b0ba5018600686b71e421a4c0eb4031806a019c4ac86990b4600c412a84b501ba1b3c15a8b74806b002c9fd400d8dd6003401a800b00c2289c9fd4061806a002c00686eb00c21a54a878a1e80c300d400680610e4a12ec9bc4035806a0184392871d00ca01e4038807680f31c740068bff13a50196030871d289101860328061001600343758079144e17ac4b9407980c2019e005863680cb003437586952a1e01840058a4480c3003437580610d2a543c0854035801a1bac597400d80ca003401a8bad071a019438e80350e52011c3928bc5178e02cc3328140806b019439280790daa00d49bc8065006a01e41c386d50e4a2a8201ac0650e0e1c9401a80790e6a21fc415872700ce131c332818c80f31ca4032804700f2003403f80b30ad501e60328729008e0e340068973001a02cc6214067944a13ba032c71d00ce01e40a0806501662fba032c71d00ca2a8a03cc71d0e4a26ec0338667154501b6a2585f106fe214c3f9833480cf019c38e95170e3a1c9433389ba80cf019c38e856280cf02cc030c0610e3a4eda030c0610e3a019639286631375018638e9516806b1c9c38e80350e4e1c74050800d00f100d60d080a0805f09c40c1401b8a0e054a00ac01504661c94363875b07a6157c01386170da201844994019a13a42340004015802a00640388b1680330ddc00c8a5111ea08cc5d84019a11e0f4c9ab40158466002c00a8bc314a208744e94015846e005493c94110d2a4a1c8c38aaf036a1d643af86f51146118441882290b5610645164015846e1a543818015268e1b644828148802b17d434a87030e8a1fec52088628017003411b802f003200349d7941100164a1c0328115097a12bc45183df03362cc4411400d8032004400c802f022a1c0c00d800d063a00540cd81aa802b4f5c00c400d80324f5c0178019250e002c01a800d03a216aa006c0190c220214017801504d21a8c187801b00da1c0c208800d0dfe50ec089812b0e4100d600c802f03460054135826900361a8c18783b900da1c0c0058611006a228c051836b1472429ca9340358d9a20c459b8066802b01b400d802f00321a8c18780190c220edc01786a304662fcc00a8758803701b400c875b03c201b43ae813f003200bc943800b011e1ce42f1803507ba07f40bc809d09f2105c9eb832f003502764118018811f00bc18e831700da1d74010896c806b00bc036875d027e021400c870300161ce42f180cd0402061401a8b6327ae1c0c313810d029900d6036800b0e720064017875d027e178c1008185019a1854017831d00da021400c81150e0618449eb81c7021a066c01a8591239501b600c802f0de62d6c00c802f022a1bcc875806d063a066c005840f082e09fa036c019005e1a8c379800b00da1a242f28b5a810b02d400c402f803200bc0d186c0805f021400c870300164f5c01786950c222e6c14985910a7641a437f827f1306092c9bf8760805f023c127800b010a006438193d7013a29cc3b0802e813b006453193d70016041404e408f801600649eb87fb005d0216360801917fe006434a86f30e06002c9eb90b117361fec13f874508ee208a036c75303c20062017d0b104fd0066036808f067e00641dc821d018a173c4bf905503fa1bac3ae4019811e0cfc2e7806d00161a6409a83b700321bac37980b90ea64154344802f2aba239424b88a9003e028c3e99416803304d41db8699011e01b40058127010a00cc00c82291152037c09d80b71e8e028c4fe40858b521324116815480330064042413fa1861d7209ac06d0016) (ReplayFast.packedGroup 6 0x1c0c02e8029018a2dec3358b80818b1c0c380904b11860cfc0b183a5168d0176380870300b9030e056849d014e111c0108001006a1c0c37587010e0a00c43ae874f0c6e08141e588a31bb234ec6f08dbf1bae379c07080f505ca018c15281e3092206f4039c03500e6357c6ad82bf1ab902b622387030dda1bac3808653162d029e2fe84470aba019c463849b0e821bbc96b81610bc1027e38186ed0dd61c04022409d806a27ac0018ddb19d2383204ac0fd0c11023e14f811e80f31bb439f8497093a1a22026c03501d600dc70983570a1a11b46bd404b853e1e6c0214037806a03ac0718d5e803301e46a3804b1a75000602f803700320e64000808f006a1c0c37686eb0e021cfc58b86590caa111c026837d07be03f411086be809b1c043818b170c6a1bac378870500520dcc58280a71a8e13b46a640378002047404780350e821c0c38087050e7e091c133826f032e224c5b58b23060200a45828121009a0d2c113817f0932114200cc001023a023c01a87030e021c1439f8019048e4374133826f032e383c6a28037057a2dac6b182a516460254014809e8033000404787030e02006404e8b1702da18d4053409d82ca05b401087410e061bb437587010e0a351c69c8d451a9a0d4c0ff84ed08da05bc2858655170e0c2ca738d3708c606c408d4065806a027200cc001006a019400c809d853a0a6c6a04065823a008401a8ded1be634f46c98df1111a1df4406806510da13b46fb84471bea248c2598df9238637ea032c6ed0dd602b200cc001023a008437686eb00ca366c05680351b2e0b9c69a803b1b3a366c380886d003213b42238d9f0c7a48644dd809d04860d22032c0010042023c01a87030dd61bc438080c306e6383c6a28e27111a00ec3be87a521ae031403b886d024213b4715844702fe15747148dc900ca050c53b842b295e26ea062c11d0dda1bac31a86590caa1f242238e011c560614182887501fa069471640c38002047401086ed0dd6019c056c6590caa111c4b240658242048c01a863d1c2635246e683cf0a91006608e80210dda1cfc2288185093203f400486090d1500063818701162e008404780350e821c0c37686eb0e021c140328447087a02b432a800102be05c400c8d411c2e365c6e28ded01d20a749c88e0f0186181c0638e188033023c0328447015a00040b8815f0dda1bac32a843d0c6a00843a087030e021c1400c8d4d1a6a34f469c829b018a030c3038d4f018f2adc03885ef0a1e19ac67d40c59a7234f469a80350dd61bc4380870506e635141ef87f7068a07ac5cc85431821030e185820308c606ea00cc08f00ca111c056800102e2057c37686eb0caa18d4010870301d60a94446877d0f0a435c3f29203003216ec07580350e7e0b747038deb1b2a370c07a8ce12722077c0078e01155a144c2878e0880330af417287c906220f3c6e040018dda1bac32a8635006a1c0c6998d7b1b0235dc38f924305ce1df43bf90d70f161f2413e8d790476000400c86851b0a48fc1cb8778800300d46bd82bd059a000491f86851b0902b601a87030c9e3fec6c5826f1a6635ec6c082eb0dae0af45294065815a00a41ba8064817718f44dd40b98c6a2c5a05acb6b04dd02b637686eb28ea1e6432c40a780761c0c95a826f006a0594056834306aa029c6f9809d1c2102b615e80350e021cfc1be80ad07960f7c28580c308da37dc0928e16814f00ec01a834306aa029c6fb809d1c2d029e27680a6815b00d4380837d1ce20f7a053c70506ea2e62051c7030e0a0fbc2378422811f023c70e805f80be00d438187050e7e09bc3b292450846120c016408f8e064004137808f1a85027614c82e71ab22e0a047c0351c1a0af438187010e0a0a9492188930b821dfc36b878b1c4a023c04e8029161a2bac201839515be21ac50b80a71ac10276380870311261c1404e84b501462c34575840315bd028e3818705006211ac55383c11c3502763818701070e54dc0238ac2811f00d45904079807e00f46ef403593da00d2038c70b0e31018638187010e0a0284464897904c21c2c680403581fe00d2022c659162d00d601a80610e061bb437587010e7e0114ab5808f04de0ca410284b11bc201c447f865900f1023e01a80bb011d01e6380873f137648044f94035805200d2022c0790dda1cfcab580df09620cb201ac0ff0dda1cfc01a84bb008a55ac19640458e061d0419f84b5046e28bc49d8af703fa034c0ea83d0806b1c0c023803501622bfc1c98b73017619c468b4035806a0114382803111a21c0c023870b0e6a221442a86ed0dd61bc437780ad295e17dc2d680a3040e04f424b809d17a20e541c98a6516e219cc0638972813b00d4382803111a21c0c023870b0e6a21fc41584f1023a00d4382803111a21c0c023870b0e6a221442a87410dda1bac37886ef295e17dc2d680a30b6a081c09e8a2103b24bb423a8c7d070a04ec07c40458e0a00c44688703008e1c2c39a887f1056027405687050e06011c385803111a21cd443f882b013a011446c40ad8e0a00c44688703008e1c2c39a887d208e33446738c1311de313a04ec7050e06551c83c8cf480c31bb439f956b00c201e443840658e021c0c44989c7071a53c465840618dda1cfcab5874100ca12ec25e84b5046e15b412a8a2f0b9604a404d813701e601840ea8889011d)))) (q (q (ReplayFast.packedGroup 6 0x12fc25d80350e7e1b7c00c813903de00f401f801f1c2e03ac15282e9135a01040e1401f8072000401a873f0dbe00ec00f81651b89007e01f81ef027203ac15282e90386123435a8165003e373c236850b145500f622181651b950066221803501d200647088021054a466403e8e27176e1e1200cc0350032385c1528021248646643c28bb71c55006601a87050bde013c0c7954701621e0c09087c30032057c6bd83cd1afe00848cc403b8072000436a80350e7e00ec7068e23007a010c6e384bf0976012c71085ef009a110c70e86df009e0084152878523321f944458e1a809b388471186eb0dde387c299850d1829012e25f80351c1a018c36a873f088e1b7c70f8021054a12448cc80551c35010e000803b007a07cc07e87410dda12ec258823902b648844669182807b00d437683db07c207fc07e84b1012a051a01dce231b3200ec28785171c42111c70f403b8072000401d853f0316062425b83571ac221a43be87a514ae48ac6d9403b807200d47108e0d088e112c70f8e1d054a27c201cc6eb0dde353c01c8d350076353429b850f08da34cc00087030e021c1425d84b700e2028400d8d4302e234e42f7954719f6065441a403b9a9e00e469a81ed088e112c6a48d470a2e12448ec881320d6555c4c38d328073350c6a787410e0a05b40b2815f1a9a34e43038d330bde11b4aa3850d09da35242218d46806f00d46f882991c1d007e00f817102be363a00fcd7302ca35ba00cc1e315f1001601a87030e7e091c05a4001806a0004002801f08a200646a08d4d1a7601cc15080368033001400f8451000200d400c8e171bb238441518623006f1c0c3808705162e2c34572843d13450066002801f08a2000400c87030e021c1407582a500ea1df486b803700722c5c31a843d119212d401d8b0d160a2b7c2018ddf19d237ca01dc701005204ec1be809c807300dc000801f003203ac15280750f0a2184002845100421c0c37687010e0a1cfc0338635129e10f42e086d71bd238d4311867700e212d43458689111214ec180822b0b9500de000801f003203ac15280750f0a21843f2877d21ae00146f28e310c4600dc71f8039007600f436b8e470d0a01a4703403d8e061c04694827700524104703403b8c6a253c33a86d71c8d00e600080051bca1c0c3808df7162e18d46744037800200146f2801f1c62188c00c80eb054a01d43bf880708a2126401086ed0e7e114c7bd83e71ad6102407a8467098600dc06c84a6806f00843a080df11f200d4381851d0a520f7c3c8401f800a0004221809f00f2007c6a68039006e38fa01cc0351c2e379438187050e7e0fbc23c846f00ba2b4c1708d6b1112029a01bc005003e353401a8e170002379401e8443011638e200fc443013e01e40108035003e012c021803700b203a46e2851d009a386201bc001006e110c0028c27035e03d4021804b003e027c03c8021007200f4047808b0f061f0c01d8091014638ec3b68dcd045625e2051c49b01362094261403b835e03d40e48dcd074e1db471485291c7500e607581af01ea018c221807900423784245808b007635d40e48dbf111a03043c18ddd0f8614a43b68de6806f010c025801f0002110c01b8059014637846ad80390115028e39f803505c21c0c38289f70e0200f4047877f0f16022c6b382c50fa206bc4ff888906b2360a045c7030e0202e43ee4059800200d438187011c263764151803d01724072021c04b003e0004221809f00f2008401a87030e021c1423384b509061bdc01b81db0086384c6ec82a3007a0d8c80e850b156e197c0384043806e0a940218de11ab6122c01c81c30fba0d8c17582e90c6a14346f48ddd2386379a021c03d011e1df43bf88030f16010c9cc8d668097007c000803500b2119c23784831bc638540258d6880b3007c0008443013e01e40028021006a1c0c382808b01ea309c23c8059035e38dc6f18e15084600f404783e30efa1e0c40687c31712390c24e84c301be17b410f81db27be373a045c7030e0a27dc00f80010886027c03c80350e021cfc17080a313fe22240568dd91abe35ec576808b01560d62056c00111121cfc01a82e10e061c0405682051ab502b6152800111121c045de40a78e061bac380870500d20b141ac8a1d267e35e2051c037006a06bc02e8de31c2a35a4150922722421f4202ec7410e061c141f780a315a6029a00fc0010886027c03c87410e061c1400f8d4b07de11e423780a315a60174053ca23108e076203cc6ed0dd60c243298066803f007c01a8d41000234ec1508005088601e40108741014e03d461391430986037c0d782bd0bda087c69c8607042a080c6a240a7803e110c6a480011a7600d46a087030e0234c402e81af0fa21e3487b80b91d9d017669d80351a8234c4162873f05c21c0c38289f70e0227fc44483591a65007e2218d4907d2122c0008d3b006a350423384831a62010c3c4880308b100160108001006a1bb437586f10e7e1bbc223844b0032027c05380ad093a0c240338635000a0b8416d80f501be231c342813d003e15b402e40739a76188c6a34005888e027c829800480bb1c043778b2300524a14099401f806a353c71d8e190fba3902002c447013e02b4184849d0d4e14fc01080010e821cfc06191df00ba01cc07a8005109206b406f8605003e0d9c0cf8ba480bb) (ReplayFast.packedGroup 6 0x1c042248045000200842268e1d089e388401a8e0d16720c246ed84630542188c58987030e021c144d24001801e002400980050de21c0400094ab0035000601a80091c1e00146f882e71a8a03ac01b80010daa0f2c0d983148013004c0008009006a1d0439f86ef0dbe12fc00c95790bae0a3200cc0010e7e00d425d86df0de20014004801f20ba1ffc1ef8018803f000425f8013004223a2009c0010dd6003c15386f1001e000425d80090936001401a86eb2a7a50d410083df06e600640098d44801f002400084bf09361bb410185b7028d001600780090002126c25d801f1a9200ac00281fd276a54f42f38d4b0a1615cc5af87f0800b000425f80350e7e008c00282410dbd001600f802b006a000425d8009040607dc6a283df000a0062011c02b001e007c6a480351a82000425d800909361d043778d4b2322008c24583e903b6080c0fb850b0852351469c90f705d203b446d402b80021bb441080010e7e1ff400280010dda00ba00fc00109760024376873f000a007c01588650ffa00be82084d08057007c0028001097612fc00780090dda1bac37780d70baa10ec321802b060e0a1200fc005000212ec25f80090936003c01a87410dd61cfc37780130aba14e410095771179004e00084bb0012126c01a953d0bc250d400981fd0ae60f7c00c8dc91b6a007c44e8e2b1afe05e4054401f8e0a1c0c38080710142011c0d040198e061c040424005800200d439f86df0002001435a92e4800b1d04004849b000212ec25f802f061200d438187010e7e001416d80210052147404d8205034e36fc6d58dd91bae37741e68382801f00d40078009094a00043a086eb0de21c04382873f0dbe12ec25f8447003200bc6a68d351a8a007c69e837300ca0d144ee401f8042000401a873f0dbe111c221894f06121aac142400f8012129400086d5006a1d0439f8019097e12ec22186df005e003c7138e111b3a03ac1528021272201f46f9878506121f9428e888b1b95003e00080350e7e1b7c00f800f05460a746ec936d1bd9003e00c8035003e365c3a08009094a000425f84bb0e7e1b7c0178e0f007e01ec3be87a521ae00e46f6922d001e094201cc035004200646cb80010e7e1b7c25f800906120a1404d81571b6246e4827401f807e1d0400484a5000212fc25d80350e7e1b7c01780eb054a007c03a402f8eae0c2c0a5401f8f0a1f943be87a501d6006400f803900021b5401783128073000401a873f0dbe0c2425f801900120ba41728d9b1c020084827809b068643646da402f800200d439f86df0612110c223894f097e002425282bd262204b4000401f8fca000401a873f0dbe12fc00486d5003e37c4010888b005e370200fc0210fca000436a80eb05ce0c541e586f10dd60dcc01a873f0dbe12fc004801f11164e446c7802f83ee0a3200fc70100370df470d4019801214b410080010e821bac39f86ef097e12ec073953c801300ec01c806300021b5401a873f097e0024223844b0dbe006470c8e331c7603ac01f83e524860084152877d0efe1e143c087a50fca1ad400d8da502f205fc6c48dd3020616cc0ef888b2b1207041a18e2d0e36145411d833706160a441428df903f60b9c1228dbd11b6484c44e401b806a386400f8e2d1116059c6e94019806a1cfc36f844b088e1b540b6817902fe0064075888d00420a943c187850fca1ad400d8d9f1b0637344458e2906160a140fd81b91b71006e44687850fca1e043be82a501d6018c2488a771246364c6c781e3111602246cd83511b29006601a8e111c26365c6bd84910a2e0122004c0010dde1bac00c8533001212ec01c8451006a1c04382805f119201841528dd88013002400c803900c600d47228e171c5638e407582e903de12440df8a028013006400084b1097e00e401a873f00421b7c8cc800906160a140fd802f1b46391470b8dd11c720a9400d8a92805f00642288001096e1d04377858f2abe1c0c38289f70dd614cc25d80390e0202840c289ff035e0e1c0178da51b42363c6c68d9f0bde15d44d08cee805f00d49338c511b6236f46dc888d0037248c3be40198072000401a873f08861b7c00c801b061600bc6ce8e331c2238c40f680210a1e03ac1528285155a07ec0838db6805f00d439f86df06161bac3778537096212dc25d84bf0e820084004828503b607ec2c7853b005e38646cb8e171b8a36c470a850f0bde2c7a017c4b70e821bbc2c7853b007e1bac29b80350e7e1b7c15292430efa1e940178da31c8a38fc6dd848d21b207141a1836d1bed00be38284bb0e02232200dc6eb0dde006429b8001097600e401a87010e0a006c707803d1c55006e37586ef003214dc0008035088612ec01c87010e0a006c708803d1c61006e00080390032010437586ef0a6e12dc25d80350e061c04382802f1b2e385c28780710036100c66b8029008d00be01c803f0002006402081ef0dd61d743778537006a1cfc36f84b709761b543a087030e0a03ac15282e914a6070c15e848d0d6a00bc5158de30b1a188c37440418dd61bbc29b8705097600d43808e191c8a00f615288c88033000401a873f0dbe110c25f803b00721b5400f80191c3238cc71682a524861e143f2888b02ca374a00fc3530702466200cc0010daa00e401d84bf097600d439f86df0032007c0b28dc8803f000436a80390076)) (q (ReplayFast.packedGroup 6 0x12a027c11500961dcc0228663009b0e1c00340038006511a025c003277101260018c36808f000c2b14045800626ea021c0032889010600185cc807b000c4e9403980062cfa01bc003177100ce0018ad08063000c4a2402d80063182015c00317ad00a60018b908047000c5e540218006321a00dc0031891004e0018c848023000c62a400b8006265a004c00317f9001e0018ac8800b2a8c001c029003600440028003022a013c003807e8007004c33480110d32006c308800500124f5c0c9873306fa000c0058a5d05920f0400988f70536402a00dc00900221a640058049010626d418f8037007204ec05b803301e22dac052805b056a27f410e80868023011c2e7800902022b1a005c00b0c6e002405f80308013012c36081dd000a2932003c38720e9001602380050b9e004c3388005008e00a4004843d0e56004400380410e6e1dcc00d86171a56345c0268ce30cb2151c591817d209500260028047003600a4003873700821ccc0388023110a2154004887d208e17c40154009800a011c00d80110ee6001c02080130ce227d2003c005003600443b98699000e00f40048021008e279c34c803d005a16d4088402d808e2362010c047000a00a452c8013004200b40228042809b31e41d28c24808b004c3388a7b074a0112021c047112a010a016c005016500860238d0300de346a004c0070052185c39584db087a0dc401640078052185c01980212962001400d804700221dcc00980070ce234aa003c00500221dcc0268007008a001431a83a507160022021c67119fd001e0088019009a0014014801b0ee601142b48699074a010c003404d808e001401480110ee6004c3388c248043185c59182890d96301a003c047001e1ccc02686e900e2008401184cf000d013602389131851006e34c8029125500460028048800f221442a887d208e21fc41f8047001e1ba42bb845324821a9c9ae85f11a350016014801b009a014430b8695021250c49b58005002600f409b82c90ada0044003401b8d2a4daca18810923ba014401e801a809b02bc0098733009a19c40a0404d80a21a54ac7936b009a0e1c0298543072a2ffc5244053872a2ffc52340518d2a563c9b5804d0a3202bc34a936b2b1e01348ee84010062234439a887f1056013c03f83871792314a027c67100250136514824704a5012e02383d08093011c3c84013808e012c2df804b0322012408c804b0026151c21c4013823200c4024804b009a17041c3801315950136014866510461004018804b070e2aec5658ac5052e24dc51e8abc80970134072804a809b011c54e404b808e2a745438031009217b454b8aa514124284442885527ae17c414b85b10b5a09a41358219001d004e0098296809301240588297152200641d94049870e0a5c0c880190039011e01485eb069a006402340458fce19ac48540438b4e159c39b80fb0066138201bc5a9006d010635285a10049000600080d4807f0004948403d80020bca01dc001137900e60009346806f00048b140358002418a017c00128a500b600086fe8057007460f88dd1a35006e34a86110035009600087448047428412c40219a0628fc62d401f8002415200cc001144d004e000869f0b624d1c00740058d2a1b8c002400f8032424400c8ba30032004c2b28093003e326c5cc800f194615042c08019033a007c65380930d4e1aa46529431179a509a007c01f0032004c0078be116a1004e00c8ba30026007c00c857123362b3c3318ca48033007c00c8ae2803f0e141c68b9c8033556c04b8018803704dc06482b92571006600980990032556c3388a99070e2afa00cc1150179004e631838717b5003e00783871461003e5258395173900262f58a6d142219c453784bb165a26ac53440059646482a000c005006a1cfc36f80010e061c042249475162d0016000800500261c0c37781690dd6003c494817b03021d043038b3900121bb438087050892196400d89bb00e2198c464400f8002001439f80130e0609bc028924502ea00d4016816901de40040bd8b390dd61bc42898373001d004e0028001030200240028001006a1c0c380873f0042006470b8de500360a8410282db164600940bd837500262b6200cc021003200240028001089a05a4236811d0c16007c71785111b3900862248000803f1c0c380870509da188c672401b9bee1bb437587011c72196405d40198012001400080350e061c040ba8d751af60a845868623089a3602004c005000205ec0044013806a38ac70b83cd1ba1003e0008081000a05a40c080350e0226e49f3817280130014009800f0012000401a870102d2020401080290a262c1a007c00f000900260028001001200640c0870500021bac377816902ea24a46b98d891b0e17bc0878a8c80330014000818100321d0408e81d30012047400087030dd61c143778449089a14cc0148047170e1c2c6d1899f1ba2391471885172b12124402940198012001400086eb0dde004c22784490a66006400280130e0a00c43538001006a1c0c38080290bd605a43858a211372501c82540198e061c043828d8700e219bc464401382ea0002007c1810001002600280010e82060430340058002001422780351c1a000438087051c42002446480610536033c6ed400980021bac377850b00ae057488a40058976000438186ed0dd6) (q (ReplayFast.packedGroup 4 0x1602386d5070e00e402383870082002c002804c800701340208019070e000c00e8021000e00dc024802d21323ff2003c041008e1b541c380390016011c002c66700aa0112000c00700660104000850b008600942f6806b007e00ec00780450026009400085af0a16014c00380232802001403680288003011c02080070056001c1c3804300a60034018803d00a24684983875d07720edc00a86990196005c01380012a1a505c454805b008a1a0c15b865f009605340c3802f022e28e2028c5df0062010c2ee88a900a2005434c83df076a1d5c000898924f2490403b402b870e00aa029c0530b4e04c4021822903a6301488f805705aa50fc4aa94230c81015e09885670a11014e0198006804b010400980570161004e1c380078082016434c805d0086017c01280530d320144009806b000e199c495804480bf447c01e405d8d320094007803c80b702343dc40598082015e00c803c80a715cc2d5400f8b3a003a027c6990105011e0278046807700ec5d740098012013c0a040098daa224c004804f007a050402b80530089015e02b81190045015e00c86a30062015c415805509ce00ac05081ca80af139c058803110a2015401580a128dd015635181451479014e333800480a322ec027c04300820144027800480a31dcc02281150cc6) (ReplayFast.packedGroup 2 0xca0f8000800720cc000c0430006001c0028000800f01040278003141600f2002c5a5006a0102001c0410006002400080350b5200f2001c03d0006000400f804080070e1c0028003023a010c0208019008e00740108011006e00b40248229146e006c2f8871110a20114415869920f2515c20091dd0095)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35676 : (runProg 6 (evenMask 217) (s35676,get4 s35676 0) p35676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35676 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7643 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),Z4722,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5420 u93 93),Z1712,Z1712⟩,⟨(R u104 Z2489 104),Z6458,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3860,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z942,(R Z5060 u84 84),Z942,Z942⟩,⟨(R u104 Z1962 104),(R Z5579 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2757 117),Z6780,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z387,(R Z4190 u90 90),Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5173 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z5805,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6937,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4396 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u30 Z1455 30),Z5311,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2326,Z6138,Z2326,Z2326⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7751 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),Z4927,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨Z2560,(R Z6554 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z270,(R Z4051 u84 84),Z270,Z270⟩,⟨(R u52 Z983 52),(R (R Z5085 u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2018 71),Z5622,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6814,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z459,(R Z4263 u90 90),Z459,Z459⟩,⟨Z1224,(R Z5195 u90 90),Z1224,Z1224⟩,⟨Z2222,Z5852,Z2222,Z2222⟩,⟨(R u121 Z3047 121),Z7056,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,Z4440,Z632,Z632⟩,⟨Z1560,(R (R Z5334 u90 90) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6210,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4953,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5516 u93 93),Z1817,Z1817⟩,⟨Z2629,Z6662,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),Z4112,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R (R Z5108 u84 84) u93 93),Z1079,Z1079⟩,⟨(R u104 Z2076 104),Z5710,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2858,Z6852,Z2858,Z2858⟩⟩,⟨⟨(R Z517 u12 12),(R Z4306 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5222 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨(R u126 Z3205 126),Z7173,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z679,Z4579,Z679,Z679⟩,⟨(R Z1601 u93 93),(R Z5373 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2426,Z6298,Z2426,Z2426⟩,⟨Z3471,Z7532,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z879,Z5019,Z879,Z879⟩,⟨(R u117 Z1911 117),(R Z5557 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2668 52),Z6750,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z334,(R Z4152 u84 84),Z334,Z334⟩,⟨(R Z1128 u94 94),(R Z5148 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5774,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6892,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4359,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1384,Z5263,Z1384,Z1384⟩,⟨(R u100 Z2279 100),(R Z6062 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3263 u125 125),Z7244,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),Z4642,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5396 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2448,Z6374,Z2448,Z2448⟩,⟨Z3547,(R Z7591 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7674,(R u1 Z12 1)⟩,⟨Z761,(R (R Z4905 u84 84) u90 90),Z761,Z761⟩,⟨(R Z1735 u36 36),Z5432,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6482,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),(R Z5070 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5598,Z1977,Z1977⟩,⟨(R (R u117 Z2766 117) u125 125),Z6794,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z5814,Z2188,Z2188⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4402 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5318 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2336,Z6158,Z2336,Z2336⟩,⟨Z3372,Z7328,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7763 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R (R Z4938 u90 90) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1787 u36 36),Z5498,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2605,Z6574,Z2605,Z2605⟩⟩,⟨⟨Z294,Z4062,Z294,Z294⟩,⟨Z1025,(R Z5089 u84 84),Z1025,Z1025⟩,⟨(R u71 Z2023 71),Z5633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2830,Z6826,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z467 76),(R Z4276 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1231 u84 84),(R Z5200 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R u121 Z3057 121),Z7070,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z649 u93 93),Z4464,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1574,(R (R Z5339 u90 90) u93 93),Z1574,Z1574⟩,⟨(R u126 Z2394 126),Z6234,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,Z7475,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),(R Z4970 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5540 u93 93),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2655,Z6713,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4126 u84 84) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5113 u84 84) u93 93),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2863 117),Z6866,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4314 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),(R Z5232 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2263 u36 36),Z6002,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3231,Z7202,Z3231,Z3231⟩⟩,⟨⟨Z689,Z4592,Z689,Z689⟩,⟨(R Z1605 u93 93),(R Z5379 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2430,Z6314,Z2430,Z2430⟩,⟨Z3498,Z7561,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z5036,Z897,Z897⟩,⟨Z1931,(R Z5564 u93 93),Z1931,Z1931⟩,⟨(R u52 Z2675 52),Z6757,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4166 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5154 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z5780,Z2140,Z2140⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6897,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4371 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1388,Z5268,Z1388,Z1388⟩,⟨(R u76 Z2284 76),Z6078,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4668,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5401 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2452,Z6398,Z2452,Z2452⟩,⟨Z3568,Z7597,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7701,(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R Z4915 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6502,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,(R (R (R Z5074 u84 84) u90 90) u93 93),Z969,Z969⟩,⟨(R u7 Z1995 7),Z5607,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6799,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4236,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,(R Z5184 u84 84),Z1203,Z1203⟩,⟨Z2198,Z5827,Z2198,Z2198⟩,⟨(R u57 Z3029 57),Z7018,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,(R Z4412 u93 93),Z609,Z609⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5325 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2345 u125 125),Z6178,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z7358 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7779,(R u65 Z32 65)⟩,⟨Z800,(R Z4944 u90 90),Z800,Z800⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨Z2611,Z6614,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z302 7),Z4072,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1047 u53 53),(R Z5096 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5641,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2850,Z6835,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z479 76),(R Z4284 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5205 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨Z3069,Z7096,Z3069,Z3069⟩⟩,⟨⟨Z653,Z4554,Z653,Z653⟩,⟨Z1584,(R Z5344 u90 90),Z1584,Z1584⟩,⟨Z2404,Z6250,Z2404,Z2404⟩,⟨Z3441,(R Z7491 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R Z4974 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5546 u93 93),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2659,Z6720,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),(R Z4131 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5120 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2099 57),Z5755,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2869,Z6884,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z529 76),Z4332,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1372,Z5239,Z1372,Z1372⟩,⟨(R (R Z2268 u12 12) u36 36),Z6026,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3254,(R Z7217 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z699 u94 94),Z4602,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1637,(R Z5384 u90 90),Z1637,Z1637⟩,⟨Z2435,Z6334,Z2435,Z2435⟩,⟨Z3505,Z7575,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z913 u84 84),Z5045,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1952 104),(R Z5569 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u52 Z2684 52),Z6766,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4172 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5159 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5790,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4383 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1392,Z5279,Z1392,Z1392⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6106,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),Z4686,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5407 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6414,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3574,Z7602,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7729,(R u65 Z20 65)⟩,⟨(R Z784 u12 12),(R Z4920 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u100 Z1752 100),Z5476,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z6522,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,⟨Z976,(R (R Z5080 u84 84) u90 90),Z976,Z976⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5616,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6808 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4258 u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R Z5191 u84 84),Z1212,Z1212⟩,⟨Z2210,Z5841,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z7037,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R Z4418 u93 93),Z623,Z623⟩,⟨Z1553,(R (R Z5330 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2380 126),(R Z6194 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7394,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3727,Z7829,(R u1 Z36 1)⟩,⟨Z808,(R Z4949 u90 90),Z808,Z808⟩,⟨(R u100 Z1796 100),(R Z5512 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u52 Z2619 52),Z6638,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4098,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1062 117),(R (R Z5102 u84 84) u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5650,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u117 Z2854 117),(R Z6844 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z493,(R Z4291 u90 90),Z493,Z493⟩,⟨(R u121 Z1276 121),Z5209,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z5970,Z2239,Z2239⟩,⟨(R (R Z3119 u116 116) u128 128),Z7155,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z663,Z4564,Z663,Z663⟩,⟨Z1589,(R Z5349 u90 90),Z1589,Z1589⟩,⟨Z2409,Z6266,Z2409,Z2409⟩,⟨Z3447,Z7508,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z4981,Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z5552 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2663 u116 116),Z6735,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u84 84) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),(R Z5125 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z5761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z6888,Z2908,Z2908⟩⟩,⟨⟨Z545,Z4344,Z545,Z545⟩,⟨Z1377,Z5246,Z1377,Z1377⟩,⟨(R u76 Z2272 76),Z6042,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7224,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),Z4616,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1653 u94 94),(R Z5389 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2441,Z6358,Z2441,Z2441⟩,⟨Z3521,Z7585,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3841,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z926,Z5056,Z926,Z926⟩,⟨Z1957,(R Z5574 u93 93),Z1957,Z1957⟩,⟨(R u52 (R Z2692 u36 36) 52),Z6772,(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4184 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5164 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z5799,Z2173,Z2173⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4390 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),Z5301,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6122,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),Z4702,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5415 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u104 Z2482 104),Z6438,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3608,Z7627,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7645 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4724,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5425 u93 93),Z1729,Z1729⟩,⟨(R u104 Z2495 104),Z6462,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z943,(R Z5062 u84 84),Z943,Z943⟩,⟨(R u104 Z1963 104),(R Z5580 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2758 117),Z6789,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4191 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5175 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z5806,Z2185,Z2185⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6955,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4398 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1461,(R (R Z5313 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2330,Z6142,Z2330,Z2330⟩,⟨Z3355,Z7323,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7753 u28 28),(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4931,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R u52 Z2576 52),(R Z6558 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z287,(R Z4058 u90 90),Z287,Z287⟩,⟨(R u52 Z986 52),(R (R Z5086 u84 84) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2019 71),Z5625,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z6815,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z460,(R Z4264 u90 90),Z460,Z460⟩,⟨Z1228,(R Z5197 u90 90),Z1228,Z1228⟩,⟨Z2224,Z5854,Z2224,Z2224⟩,⟨(R u121 Z3048 121),(R Z7058 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,Z4444,Z638,Z638⟩,⟨Z1563,(R (R Z5335 u90 90) u93 93),Z1563,Z1563⟩,⟨(R u126 Z2390 126),Z6218,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7416,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4965,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5518 u93 93),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2632,Z6670,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z5109 u84 84) u93 93),Z1082,Z1082⟩,⟨(R u104 Z2080 104),Z5715,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2859,Z6853,Z2859,Z2859⟩⟩,⟨⟨(R Z518 u12 12),(R Z4307 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R Z5227 u93 93),Z1341,Z1341⟩,⟨Z2245,(R Z5990 u28 28),Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z7175,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨(R Z1602 u93 93),(R Z5375 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2427,Z6302,Z2427,Z2427⟩,⟨Z3472,Z7535,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z5022,Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z5560 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2670 52),Z6751,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4154 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5150 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z5776,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4362,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1385,Z5265,Z1385,Z1385⟩,⟨(R u76 Z2281 76),Z6066,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5397 u90 90),Z1659,Z1659⟩,⟨Z2449,Z6378,Z2449,Z2449⟩,⟨Z3548,(R Z7593 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7688 u28 28),(R u1 Z13 1)⟩,⟨Z773,(R (R Z4907 u84 84) u93 93),Z773,Z773⟩,⟨(R Z1736 u36 36),Z5437,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2509 57),Z6490,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z5600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6795,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4210,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5180 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z5815,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6978,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4403 u93 93),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5321 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨Z3373,Z7329,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7765 u28 28),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R Z4939 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1788 u36 36),Z5500,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2607 u116 116),Z6586,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z295,(R Z4066 u93 93),Z295,Z295⟩,⟨Z1028,(R Z5092 u84 84),Z1028,Z1028⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5635,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R Z2847 u53 53),(R Z6829 u28 28),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4278 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,(R Z5201 u90 90),Z1232,Z1232⟩,⟨Z2232,Z5861,Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z7072 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4536,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1577,(R Z5341 u90 90),Z1577,Z1577⟩,⟨Z2396,Z6238,Z2396,Z2396⟩,⟨Z3427,Z7483,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z4971 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5542 u93 93),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2656,Z6714,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4127 u84 84) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5114 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z5736,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2864 117),Z6870,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4315 u93 93),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1365 u28 28),(R Z5233 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6006,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7208,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z691,Z4594,Z691,Z691⟩,⟨Z1606,(R Z5380 u90 90),Z1606,Z1606⟩,⟨Z2431,Z6318,Z2431,Z2431⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z5040,Z909,Z909⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5565 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u52 Z2677 52),Z6758,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4167 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,⟨(R u121 Z2949 121),Z6898,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4372 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨(R u100 Z2285 100),Z6086,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3322,Z7275,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4670,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5403 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2453,Z6402,Z2453,Z2453⟩,⟨Z3569,Z7598,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7714,(R u1 Z17 1)⟩,⟨(R Z781 u12 12),(R Z4916 u84 84),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1746,Z5467,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6506,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3882,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z971,(R (R Z5075 u84 84) u90 90),Z971,Z971⟩,⟨(R u7 Z1996 7),Z5608,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6802,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4254 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1205,(R Z5185 u84 84),Z1205,Z1205⟩,⟨Z2200,Z5837,Z2200,Z2200⟩,⟨(R u57 Z3030 57),Z7023,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z615,(R Z4414 u93 93),Z615,Z615⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5326 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2346 u125 125),Z6182,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z7367,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z7791,(R u65 Z33 65)⟩,⟨(R u76 Z801 76),(R Z4945 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1792 100),Z5508,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2612 u116 116),Z6618,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4078,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),(R Z5097 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2064 104),Z5642,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2851 u53 53),Z6836,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4286 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z5206 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z5958,Z2236,Z2236⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4556,Z654,Z654⟩,⟨Z1585,(R Z5345 u90 90),Z1585,Z1585⟩,⟨Z2406,(R Z6254 u28 28),Z2406,Z2406⟩,⟨Z3443,Z7492,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),(R Z4976 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5548 u93 93),Z1871,Z1871⟩,⟨(R Z2660 u116 116),Z6724,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4132 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1115,(R Z5121 u84 84),Z1115,Z1115⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2876,Z6885,Z2876,Z2876⟩⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨Z2269,Z6030,Z2269,Z2269⟩,⟨Z3255,Z7218,Z3255,Z3255⟩⟩,⟨⟨(R Z701 u94 94),Z4610,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1638,(R Z5385 u90 90),Z1638,Z1638⟩,⟨Z2437,Z6338,Z2437,Z2437⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,⟨(R (R Z914 u84 84) u90 90),Z5046,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),(R Z5570 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u52 (R Z2687 u36 36) 52),Z6767,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4179 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5160 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5794,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6913,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4384 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨Z3326,Z7287,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z5409 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6418,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3575,Z7614,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4921 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1753 100),Z5479,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3898,Z267,Z267⟩,⟨(R u52 Z977 52),(R (R Z5081 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5617,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2809 126),Z6809,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z436,(R (R Z4259 u90 90) u93 93),Z436,Z436⟩,⟨Z1217,(R Z5192 u84 84),Z1217,Z1217⟩,⟨Z2212,Z5842,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z7049,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4420 u93 93),Z625,Z625⟩,⟨Z1554,(R (R Z5331 u90 90) u93 93),Z1554,Z1554⟩,⟨(R u126 Z2382 126),Z6198,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7398,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7837,(R u1 Z37 1)⟩,⟨Z811,(R Z4950 u90 90),Z811,Z811⟩,⟨(R u100 Z1797 100),(R Z5513 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u52 Z2620 52),Z6642,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4100,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),(R (R Z5105 u84 84) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5651,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u117 Z2855 117),(R Z6845 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z512,(R Z4294 u90 90),Z512,Z512⟩,⟨(R u121 Z1277 121),Z5216,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z5974,Z2240,Z2240⟩,⟨(R Z3120 u128 128),Z7159,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u30 Z664 30),Z4566,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1597,(R Z5350 u90 90),Z1597,Z1597⟩,⟨Z2413,Z6278,Z2413,Z2413⟩,⟨Z3449,(R Z7512 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z866,Z4990,Z866,Z866⟩,⟨(R Z1897 u53 53),(R Z5553 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2664 u116 116),Z6737,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4140 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z5126 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2914 104),Z6889,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z573 76),Z4348,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1378,Z5258,Z1378,Z1378⟩,⟨Z2274,Z6046,Z2274,Z2274⟩,⟨(R (R Z3259 u125 125) u128 128),Z7231,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z705,Z4618,Z705,Z705⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5391 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2443,(R Z6362 u28 28),Z2443,Z2443⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3854,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z938,(R (R Z5057 u84 84) u90 90),Z938,Z938⟩,⟨Z1959,(R Z5575 u93 93),Z1959,Z1959⟩,⟨(R u117 Z2748 117),Z6773,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4186 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5166 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z5800,Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z6923,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4391 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1439 76),Z5302,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6126,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5416 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,Z6446,Z2484,Z2484⟩,⟨Z3609,Z7629,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z7648 u28 28),(R u1 Z6 1)⟩,⟨Z754,Z4730,Z754,Z754⟩,⟨(R Z1733 u36 36),(R Z5426 u93 93),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u104 Z2498 104),Z6466,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R Z5067 u84 84),Z958,Z958⟩,⟨(R u104 Z1965 104),(R Z5584 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2761 117),Z6790,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4192 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5176 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,Z5809,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6959,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4399 u93 93),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5314 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2332,Z6146,Z2332,Z2332⟩,⟨Z3357,Z7325,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7755 u28 28),(R u65 Z26 65)⟩,⟨Z794,Z4935,Z794,Z794⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6566 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z290,(R Z4059 u90 90),Z290,Z290⟩,⟨(R u52 Z989 52),(R (R Z5087 u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2021 71),Z5627,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6817,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4274 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1229 u84 84),(R Z5198 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2226,Z5855,Z2226,Z2226⟩,⟨(R u121 Z3055 121),Z7059,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4448,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1566,(R (R Z5337 u90 90) u93 93),Z1566,Z1566⟩,⟨(R u126 Z2391 126),Z6222,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,Z7419,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R Z4966 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1848 100),(R Z5519 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,Z6690,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5110 u84 84) u93 93),Z1088,Z1088⟩,⟨Z2083,Z5718,Z2083,Z2083⟩,⟨Z2860,Z6856,Z2860,Z2860⟩⟩,⟨⟨Z519,(R Z4308 u90 90),Z519,Z519⟩,⟨Z1358,(R Z5228 u93 93),Z1358,Z1358⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7179,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z683,Z4584,Z683,Z683⟩,⟨(R Z1603 u93 93),(R Z5376 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2428,Z6306,Z2428,Z2428⟩,⟨Z3489,Z7548,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,Z5023,Z885,Z885⟩,⟨Z1919,(R Z5561 u93 93),Z1919,Z1919⟩,⟨(R u52 Z2671 52),Z6752,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4158 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5151 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z5777,Z2131,Z2131⟩,⟨(R u57 Z2946 57),Z6894,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z578 76),Z4366,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1386,Z5266,Z1386,Z1386⟩,⟨(R u100 Z2282 100),Z6070,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3318,(R Z7254 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4646,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5398 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2450,Z6386,Z2450,Z2450⟩,⟨Z3550,(R Z7594 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7690 u28 28),(R u1 Z14 1)⟩,⟨Z774,(R Z4912 u84 84),Z774,Z774⟩,⟨(R u100 Z1740 100),Z5438,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2522 57),(R Z6494 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5601,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,(R Z5181 u84 84),Z1187,Z1187⟩,⟨Z2194,Z5816,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z6988,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4404 u93 93),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2342 u125 125),Z6170,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7349,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7769,(R u65 Z30 65)⟩,⟨Z798,(R Z4942 u90 90),Z798,Z798⟩,⟨(R Z1789 u36 36),Z5501,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2608 u116 116),Z6590,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z296,(R Z4067 u93 93),Z296,Z296⟩,⟨Z1044,(R Z5093 u84 84),Z1044,Z1044⟩,⟨(R u104 Z2058 104),Z5638,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z2848 u53 53),Z6830,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z473,(R Z4282 u90 90),Z473,Z473⟩,⟨(R Z1233 u84 84),(R Z5202 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2233,Z5866,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4546,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1578,(R Z5342 u90 90),Z1578,Z1578⟩,⟨Z2401,Z6242,Z2401,Z2401⟩,⟨Z3428,Z7485,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),(R Z4972 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5544 u93 93),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2657,Z6715,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4128 u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R Z5118 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z5753,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2865 117),Z6871,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4316 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,(R Z5234 u93 93),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),Z6014,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7211,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z693,Z4596,Z693,Z693⟩,⟨Z1614,(R Z5381 u90 90),Z1614,Z1614⟩,⟨Z2433,Z6322,Z2433,Z2433⟩,⟨Z3501,Z7569,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z5042,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5566 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u52 Z2679 52),Z6761,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4168 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5156 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u121 Z2951 121),Z6900,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4378 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6098,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3323,Z7277,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5405 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨Z3570,Z7599,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7719,(R u1 Z18 1)⟩,⟨Z782,(R Z4918 u84 84),Z782,Z782⟩,⟨(R u100 Z1749 100),Z5468,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2542 121),Z6510,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z973,(R (R Z5078 u84 84) u90 90),Z973,Z973⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6806,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4255 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1207,(R Z5186 u84 84),Z1207,Z1207⟩,⟨Z2204,Z5838,Z2204,Z2204⟩,⟨(R u57 Z3031 57),Z7031,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,(R Z4415 u93 93),Z620,Z620⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5327 u90 90) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2347 u125 125),Z6186,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7384,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7819,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),(R Z4946 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1793 100),(R Z5510 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,Z6626,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4082,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1053 117),(R Z5099 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5644,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u117 Z2852 117),(R Z6841 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z484,(R Z4288 u90 90),Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5207 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z5962,Z2237,Z2237⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7100,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),Z4558,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1586,(R Z5346 u90 90),Z1586,Z1586⟩,⟨Z2407,Z6258,Z2407,Z2407⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R Z4977 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5549 u93 93),Z1873,Z1873⟩,⟨(R Z2661 u116 116),Z6727,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4134 u84 84) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R Z5122 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z5758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨Z535,Z4338,Z535,Z535⟩,⟨Z1375,Z5242,Z1375,Z1375⟩,⟨(R u100 Z2270 100),Z6034,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3256,Z7220,Z3256,Z3256⟩⟩,⟨⟨(R Z702 u94 94),Z4611,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1640,(R Z5387 u90 90),Z1640,Z1640⟩,⟨Z2439,Z6350,Z2439,Z2439⟩,⟨Z3517,Z7579,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3835,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z915 u90 90),Z5048,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1954 104),(R Z5571 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6768,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4180 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1148 7),(R Z5162 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5796,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4386 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),Z5298,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3328,Z7289,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4692,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R Z5410 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6422,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3579,Z7615,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7737 u28 28),(R u65 Z22 65)⟩,⟨Z787,(R Z4923 u93 93),Z787,Z787⟩,⟨(R u100 Z1754 100),Z5480,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6538 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z268,Z3967,Z268,Z268⟩,⟨(R u52 Z980 52),(R (R Z5082 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5618,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2812 126),Z6811,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z440,(R (R Z4260 u90 90) u93 93),Z440,Z440⟩,⟨Z1222,(R Z5193 u90 90),Z1222,Z1222⟩,⟨Z2213,Z5845,Z2213,Z2213⟩,⟨(R u121 Z3045 121),Z7050,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z626,Z4432,Z626,Z626⟩,⟨Z1555,(R (R Z5332 u90 90) u93 93),Z1555,Z1555⟩,⟨(R u126 Z2384 126),Z6202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z7411,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3732,Z7839,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4951 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1799 100),(R Z5514 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u52 Z2623 52),Z6650,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4102,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R (R Z5106 u84 84) u93 93),Z1076,Z1076⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5652,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2856,Z6849,Z2856,Z2856⟩⟩,⟨⟨(R Z514 u12 12),(R Z4295 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5220,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨(R (R Z3123 u116 116) u128 128),Z7167,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u30 Z666 30),Z4568,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1598,(R Z5351 u90 90),Z1598,Z1598⟩,⟨Z2423,Z6282,Z2423,Z2423⟩,⟨Z3469,Z7518,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z875,Z5012,Z875,Z875⟩,⟨(R u117 Z1905 117),(R Z5554 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2665,Z6745,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R Z4150 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),(R Z5143 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2920 104),Z6890,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z574 76),Z4350,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1379,Z5259,Z1379,Z1379⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6054,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7234,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4619,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5394 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2444,Z6366,Z2444,Z2444⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3858,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z940,(R Z5058 u84 84),Z940,Z940⟩,⟨Z1960,(R Z5576 u93 93),Z1960,Z1960⟩,⟨(R u117 Z2749 117),Z6776,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4187 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5167 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5802,Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4392 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5305,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,(R Z6130 u28 28),Z2323,Z2323⟩,⟨Z3351,Z7298,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),Z4706,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5417 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2485 104),Z6450,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3610,Z7631,Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z7669,(R u1 Z7 1)⟩,⟨Z758,Z4732,Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5429 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2503 u128 128),Z6478,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R Z5068 u84 84),Z961,Z961⟩,⟨(R u104 Z1966 104),(R Z5586 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2764 117),Z6793,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5177 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z5810,Z2187,Z2187⟩,⟨Z3018,Z6960,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z595 76),(R Z4400 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5317 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2334,Z6154,Z2334,Z2334⟩,⟨Z3359,Z7326,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7758 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R Z4937 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1779,Z5497,Z1779,Z1779⟩,⟨Z2596,Z6570,Z2596,Z2596⟩⟩,⟨⟨Z293,(R Z4060 u90 90),Z293,Z293⟩,⟨Z1023,(R (R Z5088 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z5629,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,Z6822,Z2825,Z2825⟩⟩,⟨⟨(R Z462 u12 12),(R Z4275 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1230 u84 84),(R Z5199 u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2228,Z5856,Z2228,Z2228⟩,⟨(R u121 Z3056 121),Z7069,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z647,Z4452,Z647,Z647⟩,⟨Z1569,(R (R Z5338 u90 90) u93 93),Z1569,Z1569⟩,⟨(R u126 Z2393 126),Z6230,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,Z7420,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4969 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5520 u93 93),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2652,Z6698,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1090 30),(R (R Z5112 u84 84) u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),Z5720,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2862 117),Z6863,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4310 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1363 u28 28),(R Z5229 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩,⟨⟨Z685,Z4590,Z685,Z685⟩,⟨Z1604,(R Z5377 u90 90),Z1604,Z1604⟩,⟨Z2429,(R Z6310 u28 28),Z2429,Z2429⟩,⟨Z3491,Z7553,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,Z5027,Z887,Z887⟩,⟨Z1924,(R Z5563 u93 93),Z1924,Z1924⟩,⟨(R u52 Z2673 52),Z6755,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4163 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5152 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z5778,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z6895,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4370 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1387,Z5267,Z1387,Z1387⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6074,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3319,Z7262,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5400 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,Z6390,Z2451,Z2451⟩,⟨Z3564,(R Z7596 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7693 u28 28),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R Z4914 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1741 100),Z5440,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2535 121),Z6498,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3880,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5073 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z5603,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6797,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1193,(R Z5182 u84 84),Z1193,Z1193⟩,⟨Z2196,Z5817,Z2196,Z2196⟩,⟨(R u57 Z3022 57),(R Z6994 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4411 u93 93),Z599,Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5324 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2344 u125 125),Z6174,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R Z7353 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7778,(R u65 Z31 65)⟩,⟨Z799,(R Z4943 u90 90),Z799,Z799⟩,⟨(R Z1790 u36 36),Z5502,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2610 u116 116),Z6602,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z297,(R Z4068 u93 93),Z297,Z297⟩,⟨(R Z1046 u53 53),(R Z5095 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5640,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2849 u53 53),Z6832,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4283 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1234 u84 84),(R Z5203 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2234,Z5868,Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z7095,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨Z1579,(R Z5343 u90 90),Z1579,Z1579⟩,⟨Z2402,Z6246,Z2402,Z2402⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4973 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5545 u93 93),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2658,Z6718,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),(R Z4130 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z5119 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2095 57),Z5754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2866 117),Z6878,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z526 76),Z4330,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R (R Z2267 u12 12) u36 36),Z6018,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7216,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z696,Z4598,Z696,Z696⟩,⟨(R u30 Z1620 30),(R Z5383 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2434,Z6326,Z2434,Z2434⟩,⟨Z3503,Z7572,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),Z5044,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),(R Z5567 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u52 Z2681 52),Z6765,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4170 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5158 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5789,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6901,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4382 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1391,Z5278,Z1391,Z1391⟩,⟨(R u76 Z2287 76),Z6102,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3324,Z7279,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),Z4684,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5406 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z6410 u28 28),Z2461,Z2461⟩,⟨Z3572,Z7601,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7727,(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R Z4919 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1750 100),Z5475,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6518,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨(R u52 Z974 52),(R (R Z5079 u84 84) u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5614,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6807,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5190 u84 84),Z1210,Z1210⟩,⟨Z2207,Z5840,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z7033,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R Z4416 u93 93),Z621,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5329 u90 90) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2377 126),Z6190,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7392,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3725,Z7827,Z35⟩,⟨(R u76 Z803 76),(R Z4947 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1794 100),(R Z5511 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u52 Z2616 52),Z6630,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u7 Z306 7),Z4086,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1056 117),(R Z5100 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5646,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u117 Z2853 117),(R Z6842 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4290 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1250 57),(R Z5208 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,Z5966,Z2238,Z2238⟩,⟨(R (R Z3118 u116 116) u128 128),Z7106,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z657,Z4562,Z657,Z657⟩,⟨Z1588,(R Z5347 u90 90),Z1588,Z1588⟩,⟨Z2408,Z6262,Z2408,Z2408⟩,⟨Z3446,Z7497,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),(R Z4978 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5550 u93 93),Z1893,Z1893⟩,⟨(R Z2662 u116 116),Z6728,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4135 u84 84) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5124 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u52 Z2885 52),Z6887,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z538,Z4340,Z538,Z538⟩,⟨Z1376,Z5244,Z1376,Z1376⟩,⟨Z2271,Z6038,Z2271,Z2271⟩,⟨Z3257,Z7223,Z3257,Z3257⟩⟩,⟨⟨(R Z703 u94 94),Z4614,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1649,(R Z5388 u90 90),Z1649,Z1649⟩,⟨Z2440,Z6354,Z2440,Z2440⟩,⟨Z3519,Z7584,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3837,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z916 u84 84) u90 90),Z5054,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1955,(R Z5572 u93 93),Z1955,Z1955⟩,⟨(R u52 (R Z2690 u36 36) 52),Z6770,(R u52 (R Z2690 u36 36) 52),(R u52 (R Z2690 u36 36) 52)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4182 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5163 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z5797,Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4388 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1427,Z5300,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6118,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,Z7294,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),Z4700,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R Z5411 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6434,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3606,Z7619,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R Z7748 u28 28),(R u65 Z23 65)⟩,⟨Z788,Z4924,Z788,Z788⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z269,(R Z4050 u84 84),Z269,Z269⟩,⟨Z982,(R (R Z5083 u84 84) u90 90),Z982,Z982⟩,⟨(R u71 Z2016 71),Z5619,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z6812,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z450,(R Z4262 u90 90),Z450,Z450⟩,⟨Z1223,(R (R Z5194 u90 90) u93 93),Z1223,Z1223⟩,⟨Z2220,Z5850,Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z7055,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,Z4434,Z629,Z629⟩,⟨Z1557,(R (R Z5333 u90 90) u93 93),Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z6206,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z7412,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4952 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,(R Z5515 u93 93),Z1808,Z1808⟩,⟨Z2625,Z6658,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R (R Z5107 u84 84) u93 93),Z1077,Z1077⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5708,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2857,Z6850,Z2857,Z2857⟩⟩,⟨⟨(R Z515 u12 12),(R Z4304 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1305 30),Z5221,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7169,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u30 Z669 30),Z4570,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1600 u93 93),(R Z5371 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2425,Z6294,Z2425,Z2425⟩,⟨Z3470,(R Z7524 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨(R u117 Z1909 117),(R Z5556 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u52 Z2667 52),Z6748,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4151 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u94 94),(R Z5146 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z5771,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6891 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),Z4352,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,Z5262,Z1381,Z1381⟩,⟨(R u76 Z2278 76),Z6058,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7241,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5395 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2446,Z6370,Z2446,Z2446⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3859,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z941,(R (R Z5059 u84 84) u93 93),Z941,Z941⟩,⟨(R u104 Z1961 104),(R Z5578 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2755 117),Z6779,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4188 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5172 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5804,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6936 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4394 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u30 Z1450 30),Z5310,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2325,Z6134,Z2325,Z2325⟩,⟨Z3352,Z7320,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4708,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5418 u93 93),Z1706,Z1706⟩,⟨Z2487,(R Z6454 u28 28),Z2487,Z2487⟩,⟨Z3611,Z7639,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35676 ok35676)
