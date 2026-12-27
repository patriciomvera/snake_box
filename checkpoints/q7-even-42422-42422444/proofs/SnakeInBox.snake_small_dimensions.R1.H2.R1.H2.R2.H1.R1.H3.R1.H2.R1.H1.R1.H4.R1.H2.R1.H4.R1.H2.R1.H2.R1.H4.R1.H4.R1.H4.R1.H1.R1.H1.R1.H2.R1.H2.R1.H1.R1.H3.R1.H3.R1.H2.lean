import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s18882 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035922482765021228) (lf 155653) (lf 155653)) (node (lf 1062944631225090188) (lf 8412697187890150195264) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6107619411) (lf 16040845503)) (node (node (lf 6346382602072256233604) (lf 1053967667600113764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526455) (lf 8634085152666482901082) (lf 12953526455) (lf 12953526455)) (lf 53332690034775) (lf 3359035)) (node (node (lf 12349341832) (lf 8412616112101741101100) (lf 12349341832) (lf 12349341832)) (node (lf 13490495683) (lf 828759097586614280) (lf 13490495683) (lf 13490495683)) (lf 131407277777095) (lf 3506557)) (node (node (lf 15235080355) (lf 9150611981338590085174) (lf 15235080355) (lf 15235080355)) (node (lf 12249052440094493458500) (lf 7305703377987562766374) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16040911055) (lf 1116994971498381370))) (node (node (node (lf 1597587) (lf 864793393506025530) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 8043744296414825070664) (lf 16040452267) (lf 16040452267)) (lf 6376054807) (lf 3211529)) (node (node (lf 1433759) (lf 1008908577555300392) (lf 1433759) (lf 1433759)) (node (lf 102816283967642) (lf 9150639029324633423974) (lf 102816283967642) (lf 102816283967642)) (lf 123710025212113) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 9150620983040286703660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1044957168468213768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835915977) (lf 123155772432480)) (node (node (lf 56628540153895) (lf 8412616119798322495546) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898132620) (lf 127555698245674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1085497268139327664) (lf 1117002667811340360))) (node (node (node (lf 1105927) (lf 1035933477881299008) (lf 1105927) (lf 1105927)) (node (lf 132504104607889) (lf 8855464086054305038408) (lf 132504104607889) (lf 132504104607889)) (lf 8120967241) (lf 3195157)) (node (node (lf 10805715085) (lf 1035951066443415592) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 114361558327376) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3424615)) (node (node (lf 6375596055) (lf 9150449851752004452406) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 108863999754260) (lf 44535120453641) (lf 44535120453641)) (lf 129207851638955) (lf 131950724382760)) (node (node (lf 58827831877675) (lf 9150566947541339553850) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 127557308973136) (lf 16040714443) (lf 16040714443)) (lf 991349) (lf 1053965467167572064))) (node (node (node (lf 221195) (lf 1080976071224852556) (lf 221195) (lf 221195)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (lf 999919527894007962) (lf 3309863)) (node (node (lf 945853788618670227) (lf 7379535393577343860780) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4765294659) (lf 7231799291609604079624) (lf 4765294659) (lf 4765294659)) (lf 130307497435301) (lf 3391859)) (node (node (lf 10805813393) (lf 8412679167994082541622) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249731208) (lf 828752501724708890) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1957999) (lf 1053942375476805639)) (node (node (lf 26941055131661) (lf 8265042170506912530496) (lf 26941055131661) (lf 26941055131661)) (lf 123709085556937) (lf 16577781943) (lf 109961632350248)))) (node (node (node (node (lf 1106053) (lf 837769596718497846) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 8486511185782886891584) (lf 3288719399) (lf 3288719399)) (lf 1728659) (lf 15973728446)) (node (node (lf 81605370723245044590002182) (lf 1080990364876013670) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581241) (lf 9150621008329054142554) (lf 1581241) (lf 1581241)) (lf 15101321423) (lf 3350935)) (node (node (lf 10404368998033136959498) (lf 8412679162496524402732) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369543875) (lf 891813890416492552) (lf 15369543875) (lf 15369543875)) (lf 131407143526599) (lf 109960223064075)) (node (node (lf 1351717) (lf 8855491097756464660534) (lf 1351717) (lf 1351717)) (node (lf 130305886871749) (lf 909828290939273254) (lf 130305886871749) (lf 130305886871749)) (lf 202317723713616) (lf 1026926277217255488))) (node (node (node (lf 1409359877) (lf 981886983817871418) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 9150548940839411433544) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 3178765)) (node (node (lf 1187857) (lf 1116994970222805032) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 101165405528090) (lf 1564735) (lf 1564735)) (lf 123709958095008) (lf 3539291)) (node (node (lf 87971467575436) (lf 7084387493895012302902) (lf 87971467575436) (lf 87971467575436)) (node (lf 127008023060679) (lf 1044926382410612748) (lf 127008023060679) (lf 127008023060679)) (lf 1117024664621465828) (lf 136349911965816)) (node (node (lf 1035923583015338118) (lf 8265060181606887161914) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 7305793455477668479024) (lf 5436465223) (lf 5436465223)) (lf 974931) (lf 1008918476045942860))) (node (node (node (lf 581639) (lf 918844285615964232) (lf 581639) (lf 581639)) (node (lf 1080969475564880016) (lf 9150666034429723279432) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 104576584825608357357961242) (lf 3162391)) (node (node (lf 11879456905) (lf 1117019159478976552) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702560) (lf 8781280757807751200776) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15772442787) (lf 3391851)) (node (node (lf 10671579287) (lf 8265042165009354391606) (lf 10671579287) (lf 10671579287)) (node (lf 4899512329) (lf 127556636950548) (lf 4899512329) (lf 4899512329)) (lf 1062978719843958954) (lf 900814492534374444)) (node (node (lf 102815948431523) (lf 9150593969139103825978) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 7674737355146901635140) (lf 1712209) (lf 1712209)) (lf 8121147479) (lf 1080989263955099748))) (node (node (node (lf 1269899) (lf 1080981568782991446) (lf 1269899) (lf 1269899)) (node (lf 1458340) (lf 8634058128869695373398) (lf 1458340) (lf 1458340)) (lf 6510321741) (lf 3260715)) (node (node (lf 18522218500) (lf 8486340038001930223660) (lf 18522218500) (lf 18522218500)) (node (lf 14161584323) (lf 6493947543058389352456) (lf 14161584323) (lf 14161584323)) (lf 1062975421309026468) (lf 3408249)) (node (node (lf 12953329809) (lf 9150548930943806783542) (lf 12953329809) (lf 12953329809)) (node (lf 120410282221763) (lf 936849888300892192) (lf 120410282221763) (lf 120410282221763)) (lf 13503516619794991923246) (lf 1080963975456096310)) (node (node (lf 11068316686594672508964) (lf 8043699256020504772672) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 132505178579089) (lf 16712122552) (lf 128653330300968)))) (node (node (node (node (lf 1597573) (lf 963870386285101110) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 9150611986836148224064) (lf 7449468967) (lf 7449468967)) (lf 14698569923) (lf 3227907)) (node (node (lf 1433745) (lf 1053936877918584872) (lf 1433745) (lf 1433745)) (node (lf 94905178124558541550665770) (lf 8486529217773582450784) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967070879) (lf 3473729)) (node (node (lf 102814874558611) (lf 8634058105779951190060) (lf 102814874558611) (lf 102814874558611)) (node (lf 13490495621) (lf 7305793433487435923464) (lf 13490495621) (lf 13490495621)) (lf 8781695141208057757862) (lf 100066028249142)) (node (node (lf 15369281699) (lf 8043645209526441345082) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323589) (lf 7305793449980110340134) (lf 130306155323589) (lf 130306155323589)) (lf 132507192074417) (lf 981894675969933319))) (node (node (node (lf 2483200005) (lf 1080966175620202554) (lf 2483200005) (lf 2483200005)) (node (lf 35737416572945) (lf 8855419050058031251528) (lf 35737416572945) (lf 35737416572945)) (lf 1108007568553951430) (lf 3293453)) (node (node (lf 5435957261) (lf 1117004865827602472) (lf 5435957261) (lf 5435957261)) (node (lf 12953575611) (lf 101166479269930) (lf 12953575611) (lf 12953575611)) (lf 1859683) (lf 3375461)) (node (node (lf 120957017759884) (lf 8264979114614571089974) (lf 120957017759884) (lf 120957017759884)) (node (lf 8486466154191170060422) (lf 127555697999884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076604459) (lf 117656804573224)) (node (node (lf 26940786663461) (lf 8043744288718243676218) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 1044949474571059248) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586) (lf 1026938372113596502))) (node (node (node (lf 1630343) (lf 1026930676673052744) (lf 1630343) (lf 1630343)) (node (lf 3691405347) (lf 8634058123372137234508) (lf 3691405347) (lf 3691405347)) (lf 121510733373595) (lf 3162395)) (node (node (lf 14027202705) (lf 6863008545114027376684) (lf 14027202705) (lf 14027202705)) (node (lf 106115691323553) (lf 882780298318872584) (lf 106115691323553) (lf 106115691323553)) (lf 1603345245797105700) (lf 3309935)) (node (node (lf 14966579351) (lf 7896125297933001785398) (lf 14966579351) (lf 14966579351)) (node (lf 110514274869385) (lf 7305658333195195957270) (lf 110514274869385) (lf 110514274869385)) (lf 15906726093) (lf 1116987274916986924)) (node (node (lf 129205167022243) (lf 8634112156672061128762) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 7674755370644922777670) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575) (lf 1080990363735162982))) (node (node (node (lf 9887652990688889487364) (lf 1053962170041974874) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34638307581975) (lf 8486529212276024311894) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3440941)) (node (node (lf 10256777031044682629126) (lf 7379562415175108132908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 828752500516749320) (lf 15235342531) (lf 15235342531)) (lf 65428391780423) (lf 3539321)) (node (node (lf 8265006124671624773776) (lf 8855419040162426601526) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314800843) (lf 828759099465662500) (lf 129207314800843) (lf 129207314800843)) (lf 132507192090799) (lf 918836587893719098)) (node (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353681) (lf 1007677) (lf 837764099160358956)))) (node (node (node (node (lf 1204363) (lf 1035927980323160118) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 7896125307828606435400) (lf 12819243183) (lf 12819243183)) (lf 1720516) (lf 3482023)) (node (node (lf 1695883) (lf 1035927976698888232) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 9150639026026098540640) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 3162439)) (node (node (lf 120409073868947) (lf 9150593961442522431532) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311429) (lf 8191246156226359771144) (lf 125907840311429) (lf 125907840311429)) (lf 132506789404901) (lf 117658214260822)) (node (node (lf 1026915284114751620) (lf 8633941019886220738618) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 1071984265803972646) (lf 121509793800333) (lf 121509793800333)) (lf 132506789224625) (lf 1026930675263766600))) (node (node (node (lf 13221568645) (lf 963875883843240000) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 8634085142770878251080) (lf 132503030849709) (lf 132503030849709)) (lf 1108007568553853078) (lf 3260687)) (node (node (lf 3288604689) (lf 1008926169741606952) (lf 3288604689) (lf 3288604689)) (node (lf 12819325111) (lf 127555160940592) (lf 12819325111) (lf 12819325111)) (lf 15504023779) (lf 3506533)) (node (node (lf 6375612447) (lf 7379562420672666271798) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 891803990382395412) (lf 44535120453701) (lf 44535120453701)) (lf 131407546245291) (lf 125353654517800)) (node (node (lf 1333091880732508196) (lf 8265123232001670463546) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 936856486981271620) (lf 14966989007) (lf 14966989007)) (lf 1859795) (lf 1008926172358901850))) (node (node (node (lf 13490069641) (lf 1117002669220626504) (lf 13490069641) (lf 13490069641)) (node (lf 1466531) (lf 8486511192379956658252) (lf 1466531) (lf 1466531)) (lf 999920078253867210) (lf 3178785)) (node (node (lf 10403111059) (lf 8486322023603420708908) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272032) (lf 127552475791368) (lf 106115624272032) (lf 106115624272032)) (lf 128108474425509) (lf 3441009)) (node (node (lf 1297089471455674384) (lf 8633995060882726027318) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 936859236700815496) (lf 936849887629803542) (lf 936859236700815496) (lf 936859236700815496)) (lf 16175177901) (lf 963870385144250422)) (node (node (lf 8633913990596238000266) (lf 9150639005135377612858) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 132505178595533) (lf 2023655) (lf 1117024658312331376))) (node (node (node (lf 112711552868493) (lf 1035951070067343456) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010591510958326464662) (lf 9150639020528540401750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810637) (lf 3359031)) (node (node (lf 10805764233) (lf 8633941012189639344172) (lf 10805764233) (lf 10805764233)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (lf 13208400238163494748198) (lf 3391869)) (node (node (lf 12013838499) (lf 8634085132875273601078) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 1071957877390688292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194287) (lf 1026922978950807610)) (node (node (lf 130304007577741) (lf 8486466149786613104704) (lf 130304007577741) (lf 130304007577741)) (lf 8855446076609906966672) (lf 1933532) (lf 963864888726962220))))) (node (node (node (node (node (lf 286725) (lf 1053936881274535980) (lf 286725) (lf 286725)) (node (lf 1062946280693858444) (lf 8634058116775067467840) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1761491) (lf 16510730462)) (node (node (lf 7526974222789667537028) (lf 1080989265364385892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515703) (lf 9150593986731289870426) (lf 1515703) (lf 1515703)) (lf 12913153249393488019486) (lf 3391803)) (node (node (lf 1269787) (lf 8486403088396713525292) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 7231916385199915925512) (lf 125907571876035) (lf 125907571876035)) (lf 131407277777063) (lf 3539325)) (node (node (lf 12013887651) (lf 8634112154473037873206) (lf 12013887651) (lf 12013887651)) (node (lf 12249052440094493409292) (lf 1044931881713664038) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16040911023) (lf 900825487650652224))) (node (node (node (lf 1597603) (lf 900822190525055034) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 8412679177889687191624) (lf 12819226791) (lf 12819226791)) (lf 5839052823) (lf 3227913)) (node (node (lf 1695903) (lf 1026922976333217832) (lf 1695903) (lf 1695903)) (node (lf 4362575931) (lf 9150666050922397696102) (lf 4362575931) (lf 4362575931)) (lf 123710025113761) (lf 3391835)) (node (node (lf 8043618172539877081226) (lf 8855491092258906521644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007083520195) (lf 7305586270103599759372) (lf 127007083520195) (lf 127007083520195)) (lf 136905372803301) (lf 125354795688036)) (node (node (lf 88858040197222780681601030) (lf 8855337977568157040698) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 855785096081817648) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958547) (lf 1117002668079775816))) (node (node (node (lf 73735) (lf 1053947876390813760) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 9150611991234194735176) (lf 864788446912544912) (lf 864788446912544912)) (lf 1794139) (lf 3227925)) (node (node (lf 11879456909) (lf 1117015860944044072) (lf 11879456909) (lf 11879456909)) (node (lf 35738356162593) (lf 7231754255613330292744) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3457383)) (node (node (lf 10805829787) (lf 7527172402059630149686) (lf 10805829787) (lf 10805829787)) (node (lf 4899528713) (lf 114361557975060) (lf 4899528713) (lf 4899528713)) (lf 1071986469458690250) (lf 136348502523944)) (node (node (lf 90067113590792198824411146) (lf 8412724206189379584058) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 1071971072872398928) (lf 14966972615) (lf 14966972615)) (lf 958565) (lf 1080987064931844192))) (node (node (node (lf 352267) (lf 1117004868243882060) (lf 352267) (lf 352267)) (node (lf 12416606373) (lf 9150639015030982262860) (lf 12416606373) (lf 12416606373)) (lf 1810525) (lf 3457321)) (node (node (lf 151734014066692) (lf 7896044227642150830124) (lf 151734014066692) (lf 151734014066692)) (node (lf 5033746499) (lf 7305586267904576503816) (lf 5033746499) (lf 5033746499)) (lf 1062977070778040516) (lf 3539315)) (node (node (lf 12953329821) (lf 8486466144289054965814) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 828755800259641370) (lf 1663051) (lf 1663051)) (lf 62129856929895) (lf 1053942377423388726)) (node (node (lf 24741897609229) (lf 8412616123096857378880) (lf 24741897609229) (lf 24741897609229)) (lf 132505178579145) (lf 2039929) (lf 112160655638568)))) (node (node (node (node (lf 1138821) (lf 864791194482769974) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 8634085138372831739968) (lf 4228259887) (lf 4228259887)) (lf 14698602707) (lf 135255903944894)) (node (node (lf 1187979) (lf 1117019161895043174) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 8855491117547673960538) (lf 16711688377) (lf 16711688377)) (lf 15101321375) (lf 3375425)) (node (node (lf 85232590957989897410068490) (lf 8634040091381441675308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13758963909) (lf 936849886690279432) (lf 13758963909) (lf 13758963909)) (lf 135805726941383) (lf 123154362793995)) (node (node (lf 55528357437477) (lf 9150639002936354357302) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 936849888703545382) (lf 112713566560397) (lf 112713566560397)) (lf 202317723713584) (lf 1116998269764829248))) (node (node (node (lf 4630585349) (lf 1008908581582143546) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 8265123239698251857992) (lf 35737416605737) (lf 35737416605737)) (lf 122609976631447) (lf 3195149)) (node (node (lf 1140957193) (lf 1116998268757737512) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 792724802137096230) (lf 35738356244535) (lf 35738356244535)) (lf 1013431976714698912) (lf 3318163)) (node (node (lf 120957017759898) (lf 7379535399074901999670) (lf 120957017759898) (lf 120957017759898)) (node (lf 127008023044291) (lf 828759097855049740) (lf 127008023044291) (lf 127008023044291)) (lf 1117020816129425608) (lf 102263909990440)) (node (node (lf 1035927981061849222) (lf 8633995063081749282874) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 7674737344151785357360) (lf 7449747535) (lf 7449747535)) (lf 1007715) (lf 1026932874287022156))) (node (node (node (lf 1122439) (lf 963880281889751112) (lf 1122439) (lf 1122439)) (node (lf 1080969475564863632) (lf 8265105227498765598796) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 104576584816600607743361050) (lf 3211543)) (node (node (lf 14026940553) (lf 1080992560946429992) (lf 14026940553) (lf 14026940553)) (node (lf 11806208975238779502624) (lf 675614712372822024) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 8634112179769926238370) (lf 3441003)) (node (node (lf 12819095707) (lf 8412616117599299239990) (lf 12819095707) (lf 12819095707)) (node (lf 5436416009) (lf 828752501456273430) (lf 5436416009) (lf 5436416009)) (lf 1071985919098699946) (lf 963864887317676076)) (node (node (lf 129204227498147) (lf 8634103149472806371386) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 1044943978355015748) (lf 62128917192783) (lf 62128917192783)) (lf 8121147447) (lf 1117018060974129252))) (node (node (node (lf 1400971) (lf 1117010365802020950) (lf 1400971) (lf 1400971)) (node (lf 1507492) (lf 8412724221582542372950) (lf 1507492) (lf 1507492)) (lf 15101305051) (lf 3309867)) (node (node (lf 1237015) (lf 8633913990591875072044) (lf 1237015) (lf 1237015)) (node (lf 15235326147) (lf 7305604282303086018568) (lf 15235326147) (lf 15235326147)) (lf 1062977070777794724) (lf 3424633)) (node (node (lf 15100813457) (lf 8265123229802647207990) (lf 15100813457) (lf 15100813457)) (node (lf 129206375243971) (lf 828753601907441700) (lf 129206375243971) (lf 129206375243971)) (lf 132507192090855) (lf 1116992772206690358)) (node (node (lf 11068316686594672508940) (lf 8265060184905422045248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 132506252353737) (lf 1007723) (lf 131951865233448)))) (node (node (node (node (lf 1204359) (lf 981884784794615862) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 9150620994035402981440) (lf 7449600047) (lf 7449600047)) (lf 14698569875) (lf 3260675)) (node (node (lf 1695889) (lf 1116987273641295912) (lf 1695889) (lf 1695889)) (node (lf 94905178124558541550665754) (lf 8634103170363527299168) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967038159) (lf 3522881)) (node (node (lf 120407060603027) (lf 8855419034664868462636) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571875973) (lf 1044942874816839688) (lf 125907571875973) (lf 125907571875973)) (lf 9076843046387410583718) (lf 102265051504698)) (node (node (lf 11611185285) (lf 8265006138411358617658) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 7674737338654227218470) (lf 114912724033677) (lf 114912724033677)) (lf 132507057856721) (lf 981894675969933323))) (node (node (node (lf 4630683653) (lf 1116994972639232058) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446953) (lf 9150566955237920948296) (lf 62126769446953) (lf 62126769446953)) (lf 999917328870719638) (lf 3162383)) (node (node (lf 2214731785) (lf 1008923970718318632) (lf 2214731785) (lf 2214731785)) (node (lf 12953575607) (lf 101166881923120) (lf 12953575607) (lf 12953575607)) (lf 6913040483) (lf 3391845)) (node (node (lf 2214846491) (lf 8486340043499488362550) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489772093574) (lf 1044943974596919308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13355992209000575549514) (lf 119855827861544)) (node (node (lf 22542605918217) (lf 8412679170193105797178) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 1071984266475061296) (lf 7449731143) (lf 7449731143)) (lf 2023651) (lf 1035945571099918422))) (node (node (node (lf 9740061023700435124228) (lf 1035937875927810120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691405331) (lf 8855419052257054507084) (lf 3691405331) (lf 3691405331)) (lf 122610245066955) (lf 3244315)) (node (node (lf 1543675923) (lf 7084369473998944649260) (lf 1543675923) (lf 1543675923)) (node (lf 106115288670369) (lf 891787497707831304) (lf 106115288670369) (lf 106115288670369)) (lf 13134604253569890156580) (lf 3342703)) (node (node (lf 14966841503) (lf 8043699250522946633782) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035269) (lf 828759098526138390) (lf 128107132035269) (lf 128107132035269)) (lf 15906726061) (lf 837769595577647158)) (node (node (lf 6862972516324592599178) (lf 8855473085556978401338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418129) (lf 1044946177512521798) (lf 62127843418129) (lf 62127843418129)) (lf 2040055) (lf 1117019160754192486))) (node (node (node (lf 9887797105876965343236) (lf 1080983767806247002) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 8634103164865969160278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843421) (lf 3457325)) (node (node (lf 10671546515) (lf 8265006130714777223212) (lf 10671546515) (lf 10671546515)) (node (lf 14161633475) (lf 7305649318299359805448) (lf 14161633475) (lf 14161633475)) (lf 61029808136231) (lf 3187075)) (node (node (lf 2886000675) (lf 9150566945342316298294) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 7305703376888051138596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194343) (lf 981886982677020730)) (node (node (lf 130303739125901) (lf 8043744292016778559552) (lf 130303739125901) (lf 130303739125901)) (lf 8855446076609906966728) (lf 761917) (lf 864785696924631084)))) (node (node (node (node (lf 1335435) (lf 1053942378832674870) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 8043699260418551283784) (lf 16040468655) (lf 16040468655)) (lf 14765670596) (lf 3547567)) (node (node (lf 1302663) (lf 1053942375476805672) (lf 1302663) (lf 1302663)) (node (lf 104466155454634) (lf 9150621013826612281444) (lf 104466155454634) (lf 104466155454634)) (lf 6510338129) (lf 3391821)) (node (node (lf 6862900449933387776138) (lf 8634103141776224976940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369543813) (lf 1044943974328483848) (lf 15369543813) (lf 15369543813)) (lf 128108608659657) (lf 117658214293590)) (node (node (lf 1368103) (lf 9150449853951027707962) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 828759099868315690) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587536) (lf 1035937874518523976))) (node (node (node (lf 11074117765) (lf 981890282352754752) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 9150593976835685220424) (lf 132504104607919) (lf 132504104607919)) (lf 6510272585) (lf 3293455)) (node (node (lf 5436088337) (lf 1026940568519524392) (lf 5436088337) (lf 5436088337)) (node (lf 12819325103) (lf 127555160989744) (lf 12819325103) (lf 12819325103)) (lf 15772459235) (lf 3539301)) (node (node (lf 2080595991) (lf 7896071254737473241142) (lf 2080595991) (lf 2080595991)) (node (lf 4899528773) (lf 127554489204756) (lf 4899528773) (lf 4899528773)) (lf 131407411962059) (lf 126453166161960)) (node (node (lf 1333088032240467976) (lf 8486484160886587736122) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 936857586492899398) (lf 16040730831) (lf 16040730831)) (lf 1859763) (lf 1008926172627337306))) (node (node (node (lf 900799099506311300) (lf 963882480913006668) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466515) (lf 8634085144969901506636) (lf 1466515) (lf 1466515)) (lf 999920078253867162) (lf 3211553)) (node (node (lf 14161207443) (lf 8633895976193365557292) (lf 14161207443) (lf 14161207443)) (node (lf 106115624206496) (lf 1071931485487005704) (lf 106115624206496) (lf 106115624206496)) (lf 125909316706469) (lf 3457393)) (node (node (lf 10805829789) (lf 9150503894947532996662) (lf 10805829789) (lf 10805829789)) (node (lf 8560226109437932765320) (lf 7305793441184017317910) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941) (lf 1008906381149601846)) (node (node (lf 8633913991695749628042) (lf 9150666026733141884986) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123709085573321) (lf 2023639) (lf 94568469332008))) (node (node (node (lf 95118293049477) (lf 1053965468576858208) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 9150666042126304673878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810589) (lf 3408183)) (node (node (lf 12416458889) (lf 8855301941074556616748) (lf 12416458889) (lf 12416458889)) (node (lf 55530505183301) (lf 1044926382142177288) (lf 55530505183301) (lf 55530505183301)) (lf 131407277777123) (lf 3416479)) (node (node (lf 15235063971) (lf 9150593966940080570422) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7674737337554715590692) (lf 1679437) (lf 1679437)) (lf 16040943847) (lf 1035930178205564986)) (node (node (lf 130303739076749) (lf 8634040102376557953088) (lf 130303739076749) (lf 130303739076749)) (lf 8855446076609906933904) (lf 16577847519) (lf 981879287236476972))))) (node (node (node (node (node (lf 286739) (lf 1080958479038808108) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 9150566950839874437184) (lf 1433647) (lf 1433647)) (lf 1794259) (lf 16510730430)) (node (node (lf 7527046280383705464964) (lf 1117018062383415396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 9150612001129799385178) (lf 16711622839) (lf 16711622839)) (lf 15101321435) (lf 3473723)) (node (node (lf 50031738740763) (lf 9150485875051465343020) (lf 50031738740763) (lf 50031738740763)) (node (lf 13758931139) (lf 7305703361494888349704) (lf 13758931139) (lf 13758931139)) (lf 135805324288199) (lf 3383707)) (node (node (lf 15235113123) (lf 8855473083357955145782) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 8781442903887011250214) (lf 114912724082885) (lf 114912724082885)) (lf 8855513644349823500462) (lf 963875882433953856))) (node (node (node (lf 7158066364012550996100) (lf 918836589034569786) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 8486466154184659615816) (lf 16040452263) (lf 16040452263)) (lf 47834326425623) (lf 3260681)) (node (node (lf 1695919) (lf 1035930175722176552) (lf 1695919) (lf 1695919)) (node (lf 4094124077) (lf 9150666053121420951658) (lf 4094124077) (lf 4094124077)) (lf 123709890896033) (lf 3473755)) (node (node (lf 88521223397517) (lf 9150638997438796218412) (lf 88521223397517) (lf 88521223397517)) (node (lf 118211393167559) (lf 828752500785184780) (lf 118211393167559) (lf 118211393167559)) (lf 132506789388489) (lf 128653330571370)) (node (node (lf 88859811084653856798556166) (lf 9150485882748046737466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898083468) (lf 936849889374634032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007735) (lf 981896878281670732))) (node (node (node (lf 188423) (lf 1080969474155085888) (lf 188423) (lf 188423)) (node (lf 1080969475564880044) (lf 9150620998433449492552) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 51133398212635) (lf 3277077)) (node (node (lf 14026940557) (lf 1053967664244621352) (lf 14026940557) (lf 14026940557)) (node (lf 11806208975238779502624) (lf 7305541231908302716936) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15504007331) (lf 3539303)) (node (node (lf 12819112095) (lf 7896107283534492270646) (lf 12819112095) (lf 12819112095)) (node (lf 5436416069) (lf 936857579513495572) (lf 5436416069) (lf 5436416069)) (lf 1071986469458690218) (lf 136348770959400)) (node (node (lf 90068884532267569981440010) (lf 8486511182484352008250) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 130857454469230) (lf 16040714439) (lf 16040714439)) (lf 2023543) (lf 1117015861950873696))) (node (node (node (lf 614411) (lf 981902376980660310) (lf 614411) (lf 614411)) (node (lf 12349489316) (lf 8412697199984778100822) (lf 12349489316) (lf 12349489316)) (lf 6510321755) (lf 3522857)) (node (node (lf 151734014066692) (lf 8264979109117012951084) (lf 151734014066692) (lf 151734014066692)) (node (lf 13356277955) (lf 7674521149379438624776) (lf 13356277955) (lf 13356277955)) (lf 1062977070778040484) (lf 3252619)) (node (node (lf 15100813469) (lf 8634040096878999814198) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 936849887898239002) (lf 50033081294923) (lf 50033081294923)) (lf 62129856897103) (lf 1053942375476805643)) (node (node (lf 33538124898317) (lf 8633977051981774651456) (lf 33538124898317) (lf 33538124898317)) (lf 132506252353741) (lf 206716307161204) (lf 117658213859368)))) (node (node (node (node (lf 1204357) (lf 900819991501799478) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 9150593972437638709312) (lf 3154468903) (lf 3154468903)) (lf 14430134467) (lf 3162371)) (node (node (lf 1187975) (lf 1117021360918298730) (lf 1187975) (lf 1187975)) (node (lf 2039993) (lf 9150639022727563657306) (lf 2039993) (lf 2039993)) (lf 14967070935) (lf 3408193)) (node (node (lf 102815008792731) (lf 9150548925446248644652) (lf 102815008792731) (lf 102815008792731)) (node (lf 125907840344261) (lf 127555697967112) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266394310) (lf 94568470110252)) (node (node (lf 11611185315) (lf 9150666024534118629430) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849485) (lf 127555698212902) (lf 121509793849485) (lf 121509793849485)) (lf 202317723467824) (lf 1116998270033264704))) (node (node (node (lf 1409392645) (lf 1026922980091658298) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672361) (lf 8486484168583169130568) (lf 62125695672361) (lf 62125695672361)) (lf 118211661586583) (lf 3244301)) (node (node (lf 2214731789) (lf 981894675969933352) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211743) (lf 127554489851942) (lf 35738356211743) (lf 35738356211743)) (lf 123709957996704) (lf 3342687)) (node (node (lf 990879889489084556) (lf 7896044233139708969014) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7896134315035445444742) (lf 1044931879968833548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1117024664621465800) (lf 109960223064104)) (node (node (lf 1035927981531652230) (lf 8855355991966666555450) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 8191246178216592326704) (lf 6375989323) (lf 6375989323)) (lf 1007667) (lf 1008923973335646294))) (node (node (node (lf 1237127) (lf 981894680399265864) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 8412697194487219961932) (lf 1466419) (lf 1466419)) (lf 122610379350219) (lf 3227927)) (node (node (lf 11879587985) (lf 1117021358502264872) (lf 11879587985) (lf 11879587985)) (node (lf 1441187618913386528) (lf 720650709317615624) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1876069) (lf 3457387)) (node (node (lf 14966579355) (lf 8633977046484216512566) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614661) (lf 7305649325995941199894) (lf 114912455614661) (lf 114912455614661)) (lf 16175177963) (lf 1008900883591462956)) (node (node (lf 129205167038635) (lf 8855464078357723643962) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 7674755369545411149892) (lf 53331750395977) (lf 53331750395977)) (lf 7986798679) (lf 1117018061242564708))) (node (node (node (lf 1663115) (lf 1008926173768187994) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 8634085150467459645526) (lf 1499191) (lf 1499191)) (lf 1810651) (lf 3375405)) (node (node (lf 47832447049751) (lf 8855274919476792344620) (lf 47832447049751) (lf 47832447049751)) (node (lf 13624729795) (lf 7305631303900850290696) (lf 13624729795) (lf 13624729795)) (lf 61029808365639) (lf 3449251)) (node (node (lf 15101075617) (lf 8412697182392592056374) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 7305658340891777351716) (lf 129207314784459) (lf 129207314784459)) (lf 16175194347) (lf 1116992772475125814)) (node (node (lf 11068316686594672459788) (lf 8412634137495366893632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 123709085524113) (lf 1007707) (lf 136349911810088)))) (node (node (node (node (lf 1335431) (lf 1008906382558887990) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 9150639008433912496192) (lf 11879702699) (lf 11879702699)) (lf 14765670596) (lf 3318163)) (node (node (lf 1302667) (lf 918834384642424872) (lf 1302667) (lf 1302667)) (node (lf 105015911276699) (lf 9150612004428334268512) (lf 105015911276699) (lf 105015911276699)) (lf 14967038111) (lf 3547567)) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369609413) (lf 7453376393276635529224) (lf 15369609413) (lf 15369609413)) (lf 9076870068535266164902) (lf 105563586388032)) (node (node (lf 15369347237) (lf 8412580091001303466042) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301325) (lf 1044943976341749798) (lf 121510062301325) (lf 121510062301325)) (lf 132507057856689) (lf 981894679258415176))) (node (node (node (lf 9463472261) (lf 900825489059938368) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446929) (lf 8412724213885960978504) (lf 62126769446929) (lf 62126769446929)) (lf 1108007568553951382) (lf 3211535)) (node (node (lf 3288473609) (lf 1026938369496236072) (lf 3288473609) (lf 3288473609)) (node (lf 12953575599) (lf 909823889604427824) (lf 12953575599) (lf 12953575599)) (lf 7181475939) (lf 3424613)) (node (node (lf 2214846487) (lf 8633913996089433210934) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 792716001010696212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13355992209000575549482) (lf 123154362794024)) (node (node (lf 26940786663433) (lf 8486466146488078221370) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 936853188446388286) (lf 14027448523) (lf 14027448523)) (lf 2023635) (lf 1080981567373705302))) (node (node (node (lf 9740205138888510980100) (lf 1053952274437324872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499315) (lf 9150566957436944203852) (lf 1499315) (lf 1499315)) (lf 122610245066907) (lf 3277083)) (node (node (lf 1812111379) (lf 7379517379178834346028) (lf 1812111379) (lf 1812111379)) (node (lf 869299194036617376) (lf 936823494652624904) (lf 869299194036617376) (lf 869299194036617376)) (lf 1603345245796859940) (lf 3375473)) (node (node (lf 1318945) (lf 8265060179407863906358) (lf 1318945) (lf 1318945)) (node (lf 114912455598217) (lf 7305703369191469744150) (lf 114912455598217) (lf 114912455598217)) (lf 16175177957) (lf 900819990092513334)) (node (node (lf 8633859947400709554314) (lf 9150620990736868098106) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 1044949476047454278) (lf 62128917192777) (lf 62128917192777)) (lf 16712130775) (lf 1117021359777448042))) (node (node (node (lf 81000834017446539126980612) (lf 1117012564825276506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 9150611998930776129622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305037) (lf 3522861)) (node (node (lf 14429642899) (lf 8412580083304722071596) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1044925282630533128) (lf 15235375299) (lf 15235375299)) (lf 13208400242012121219142) (lf 3219847)) (node (node (lf 11208532131) (lf 8412724203990356328502) (lf 11208532131) (lf 11208532131)) (node (lf 8634004080183119200394) (lf 1044931881579446308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192058031) (lf 1008908580172857402)) (node (node (lf 97318390243469) (lf 8265105220901695832128) (lf 97318390243469) (lf 97318390243469)) (lf 8265082710607389065360) (lf 1711434936395464764) (lf 900814493943660588)))) (node (node (node (node (lf 1597579) (lf 1080963976596946998) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 8265060189303468556360) (lf 11745452199) (lf 11745452199)) (lf 1802436) (lf 3383707)) (node (node (lf 1433735) (lf 1116992771199516712) (lf 1433735) (lf 1433735)) (node (lf 104466155454618) (lf 9150639028225121796196) (lf 104466155454618) (lf 104466155454618)) (lf 53332555735073) (lf 3457357)) (node (node (lf 8043492070650799079562) (lf 9150611975841031946284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412634141899923931268) (lf 8781541966586139164680) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905372803303) (lf 119857237549146)) (node (node (lf 30239724216359) (lf 7527172404258653405242) (lf 30239724216359) (lf 30239724216359)) (node (lf 8707854109071898132676) (lf 909828291207708714) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085498367919587504) (lf 1053952273028038728))) (node (node (node (lf 13221601413) (lf 1008911880117026880) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607917) (lf 8486529204579442917448) (lf 132504104607917) (lf 132504104607917)) (lf 8120967255) (lf 3326223)) (node (node (lf 5436219409) (lf 1117012562409111592) (lf 5436219409) (lf 5436219409)) (node (lf 12819325087) (lf 1071953476190060592) (lf 12819325087) (lf 12819325087)) (lf 15369789635) (lf 3359079)) (node (node (lf 4228112411) (lf 8486367065097252634678) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 891809487940616212) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962027) (lf 128651921014824)) (node (node (lf 1333091880732491784) (lf 8634058113476532584506) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198023) (lf 936859785516154954) (lf 13893198023) (lf 13893198023)) (lf 1728691) (lf 1026943869403299936))) (node (node (node (lf 1138699) (lf 1026932875696308300) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 9150593979034708475980) (lf 12550856883) (lf 12550856883)) (lf 999920078253801626) (lf 3244321)) (node (node (lf 12013756563) (lf 8855256905078282829868) (lf 12013756563) (lf 12013756563)) (node (lf 106115221553312) (lf 5903633718300100444168) (lf 106115221553312) (lf 106115221553312)) (lf 130307766132933) (lf 3482023)) (node (node (lf 106113677910173) (lf 8043744286519220420662) (lf 106113677910173) (lf 106113677910173)) (node (lf 1044945627757707400) (lf 7674737329858134196246) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906676909) (lf 1026920779927552054)) (node (node (lf 1417261) (lf 7896107289032050409536) (lf 1417261) (lf 1417261)) (lf 132505178595529) (lf 2023607) (lf 102265050841128))) (node (node (node (lf 112710479093893) (lf 1080987066341130336) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 8412724223781565628506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3424567)) (node (node (lf 10738647176) (lf 9150449846254446313516) (lf 10738647176) (lf 10738647176)) (node (lf 11953832472922519257092) (lf 8781397851398063046664) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 128108608643271) (lf 3441021)) (node (node (lf 11476983971) (lf 8486529194683838267446) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 828755801064947750) (lf 44535388921925) (lf 44535388921925)) (lf 16040943823) (lf 1053944576715079738)) (node (node (lf 1062946280693907620) (lf 9150548936441364922432) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8855446076609772716176) (lf 16577847487) (lf 1008900885000749100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276057837612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 8412724209487914467392) (lf 3288719403) (lf 3288719403)) (lf 1728707) (lf 16510599358)) (node (node (lf 253969) (lf 1053968767111741542) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 8855473103149164445786) (lf 16711622839) (lf 16711622839)) (lf 15101321431) (lf 3277119)) (node (node (lf 10404224882845061103626) (lf 9150503889449974857772) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125907840311491) (lf 1044931879700398088) (lf 125907840311491) (lf 125907840311491)) (lf 128108608413863) (lf 102263909990407)) (node (node (lf 8338730055520019054755) (lf 9150620988537844842550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 882806693175001126) (lf 114912724082829) (lf 114912724082829)) (lf 1974385) (lf 1008911878707740736))) (node (node (node (lf 872488965) (lf 963872585308356666) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 8634040106774604464200) (lf 16040583343) (lf 16040583343)) (lf 52232641372183) (lf 3293449)) (node (node (lf 7600842271574581133446) (lf 1053944574500093992) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362575917) (lf 101165137092630) (lf 4362575917) (lf 4362575917)) (lf 123709958095056) (lf 3490139)) (node (node (lf 121506840682637) (lf 9150666019036560490540) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 828753600296828940) (lf 127007486189767) (lf 127007486189767)) (lf 9150666052579048063176) (lf 131951865454704)) (node (node (lf 819750800901554310) (lf 8043699252721969889338) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 127555698294832) (lf 5436465227) (lf 5436465227)) (lf 974947) (lf 1008918475777507404))) (node (node (node (lf 319495) (lf 1116998271174115392) (lf 319495) (lf 319495)) (node (lf 1080961229026328720) (lf 9150639012831959007304) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 104576584825608357357961290) (lf 3326229)) (node (node (lf 10805715081) (lf 1117018059967332392) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047702576) (lf 1044912088490803208) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15772442819) (lf 3359083)) (node (node (lf 14966595743) (lf 8043681236124437119030) (lf 14966595743) (lf 14966595743)) (node (lf 44535120437257) (lf 999907975236206612) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458493610) (lf 837764098019508268)) (node (node (lf 129204361732267) (lf 8634085135074296856634) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 7305793463174249873470) (lf 16040845519) (lf 16040845519)) (lf 8121147495) (lf 1035953267949748324))) (node (node (node (lf 1155211) (lf 1026938373254447190) (lf 1155211) (lf 1155211)) (node (lf 1507506) (lf 8486484176279750525014) (lf 1507506) (lf 1507506)) (lf 6241869901) (lf 3244331)) (node (node (lf 151734014066692) (lf 8412553061706957799468) (lf 151734014066692) (lf 151734014066692)) (node (lf 13624713411) (lf 1044917586049024008) (lf 13624713411) (lf 13624713411)) (lf 1044961022799544484) (lf 3375481)) (node (node (lf 123708011454621) (lf 8855401025763917086774) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 127555698114586) (lf 58829979623499) (lf 58829979623499)) (lf 13503521126143398363182) (lf 1053942377691824182)) (node (node (lf 26941055082509) (lf 9150485886046581620800) (lf 26941055082509) (lf 26941055082509)) (lf 123709085556881) (lf 16712122600) (lf 123155772080168)))) (node (node (node (node (lf 1335429) (lf 918834390011314230) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 8634103152771341254720) (lf 4228243499) (lf 4228243499)) (lf 14430134419) (lf 3195139)) (node (node (lf 1302673) (lf 1117024659453182064) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 9150666044325327929434) (lf 34638576050203) (lf 34638576050203)) (lf 14967070927) (lf 3440961)) (node (node (lf 120407194837147) (lf 8412697176895033917484) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369576645) (lf 7305766411889671651336) (lf 15369576645) (lf 15369576645)) (lf 9076870068535266394278) (lf 100066028216374)) (node (node (lf 125905692565667) (lf 7379562422871689527354) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301381) (lf 1044939578295173158) (lf 121510062301381) (lf 121510062301381)) (lf 132507192074449) (lf 963880280480464968))) (node (node (node (lf 2483134469) (lf 1053944577855930426) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 8634058121173113978952) (lf 62126769446957) (lf 62126769446957)) (lf 122609976533143) (lf 3260685)) (node (node (lf 3288473613) (lf 1117002666804314152) (lf 3288473613) (lf 3288473613)) (node (lf 11732412989545260630046) (lf 127554489901094) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709823778976) (lf 3514795)) (node (node (lf 120956816408716) (lf 8043618185729653817398) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486430125394151096454) (lf 936849886958714892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117024664621449416) (lf 112159246352424)) (node (node (lf 8486322024707295297670) (lf 9150503897146556252218) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1044943977012838448) (lf 7449731147) (lf 7449731147)) (lf 811059) (lf 1026938371845161046))) (node (node (node (lf 1368199) (lf 1008916278163537992) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 8486484170782192386124) (lf 3959873587) (lf 3959873587)) (lf 122610379350171) (lf 3293463)) (node (node (lf 14027071633) (lf 1117024657037197352) (lf 14027071633) (lf 14027071633)) (node (lf 106115691389089) (lf 747672307484491784) (lf 106115691389089) (lf 106115691389089)) (lf 1603345245797105732) (lf 3285391)) (node (node (lf 12819095703) (lf 9150485880549023481910) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147973) (lf 6494001593950499291158) (lf 128106595147973) (lf 128106595147973)) (lf 15906726117) (lf 1053936879865249836)) (node (node (lf 129205167055019) (lf 9150611983537613340730) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843418185) (lf 1044949475913236548) (lf 62127843418185) (lf 62127843418185)) (lf 7986798647) (lf 1053968765970890854))) (node (node (node (lf 1155085) (lf 1026940572277702746) (lf 1155085) (lf 1155085)) (node (lf 34638307680279) (lf 9150593984532266614870) (lf 34638307680279) (lf 34638307680279)) (lf 14832853197) (lf 3391789)) (node (node (lf 10256632915856606773254) (lf 9150422824656682041388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 6272631650169745866760) (lf 14161600707) (lf 14161600707)) (lf 56631493189671) (lf 3473785)) (node (node (lf 123708011454609) (lf 8634058111277509328950) (lf 123708011454609) (lf 123708011454609)) (node (lf 129206509461699) (lf 1044926384021225508) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090831) (lf 900822189115768890)) (node (node (lf 97318390292645) (lf 8633995066380284166208) (lf 97318390292645) (lf 97318390292645)) (lf 132505178546321) (lf 1007675) (lf 819749700650844204)))) (node (node (node (node (lf 1597575) (lf 1026920781068402742) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 9150666030031676768320) (lf 11879702695) (lf 11879702695)) (lf 1802450) (lf 3449251)) (node (node (lf 1433739) (lf 1008906378532012072) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 9150621011627589025888) (lf 105015911211163) (lf 105015911211163)) (lf 8265145767599913156766) (lf 3342661)) (node (node (lf 102815008776339) (lf 8412724198492798189612) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758931077) (lf 7674737322161552801800) (lf 13758931077) (lf 13758931077)) (lf 9076870067985174806694) (lf 112160656154700)) (node (node (lf 15369281669) (lf 8486367067296275890234) (lf 15369281669) (lf 15369281669)) (node (lf 130306155323533) (lf 1044946175365038118) (lf 130306155323533) (lf 130306155323533)) (lf 132507057660081) (lf 1008916276754251848))) (node (node (node (lf 11074084997) (lf 918839887569453120) (lf 11074084997) (lf 11074084997)) (node (lf 91882494582086001678942224) (lf 8486511190180933402696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1108003719927611542) (lf 3244303)) (node (node (lf 5435957257) (lf 1117010363385823272) (lf 5435957257) (lf 5435957257)) (node (lf 12953575583) (lf 936845487368699952) (lf 12953575583) (lf 12953575583)) (lf 7181492323) (lf 3457381)) (node (node (lf 4228128799) (lf 9150422830154240180278) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 891795194289242132) (lf 1646665) (lf 1646665)) (lf 13355992207350703931434) (lf 125353386082344)) (node (node (lf 26940786647049) (lf 9150548933142830039098) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 127556101013566) (lf 14027448519) (lf 14027448519)) (lf 2023603) (lf 1117010364392734806))) (node (node (node (lf 9731907717) (lf 1080973872201597000) (lf 9731907717) (lf 9731907717)) (node (lf 1532083) (lf 8412724216084984234060) (lf 1532083) (lf 1532083)) (lf 122610245001371) (lf 3293467)) (node (node (lf 1812127763) (lf 7896026213243641315372) (lf 1812127763) (lf 1812127763)) (node (lf 106115624272048) (lf 999873890375335944) (lf 106115624272048) (lf 106115624272048)) (lf 128108474425541) (lf 3408241)) (node (node (lf 1297071879269629968) (lf 8412634131997808754742) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 128106595131529) (lf 1044931880639922198) (lf 128106595131529) (lf 128106595131529)) (lf 16175177933) (lf 963870384875814966)) (node (node (lf 8633913991695816810634) (lf 8855491099955487916090) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192721) (lf 1044957172628963398) (lf 62128917192721) (lf 62128917192721)) (lf 16712130743) (lf 1117024658043895920))) (node (node (node (lf 112710479126669) (lf 1026943870812586080) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015642841255) (lf 9150621006130030886998) (lf 105015642841255) (lf 105015642841255)) (lf 15101304989) (lf 3309873)) (node (node (lf 7896026205551422750854) (lf 8486367059599694495788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8338874188302428700867) (lf 828753600028393480) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 13208400242012121219110) (lf 3375485)) (node (node (lf 11476967587) (lf 8486511180285328752694) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478226456714) (lf 909828290805055524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16175194319) (lf 1008908580441292858)) (node (node (lf 130304007577765) (lf 8412679173491640680512) (lf 130304007577765) (lf 130304007577765)) (lf 8855378520966094717072) (lf 1941725) (lf 918828892453175340)))) (node (node (node (node (lf 1335443) (lf 1116992773615976502) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (lf 6376054855) (lf 3178761)) (node (node (lf 1695879) (lf 981886979388424232) (lf 1695879) (lf 1695879)) (node (lf 104466155389082) (lf 9150666049822886068324) (lf 104466155389082) (lf 104466155389082)) (lf 6510223393) (lf 3490125)) (node (node (lf 8043618172539944263818) (lf 8855473077860397006892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 56630687899719) (lf 1044949471886704648) (lf 56630687899719) (lf 56630687899719)) (lf 132506789404873) (lf 123155772399712)) (node (node (lf 56628003282983) (lf 8043681238323460374586) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707800064226900869260) (lf 936849888971980842) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1085498367919390896) (lf 1080973870792310856))) (node (node (node (lf 13221798021) (lf 1026926278626541632) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833297) (lf 8634103157169387765832) (lf 132503030833297) (lf 132503030833297)) (lf 8120885321) (lf 3178773)) (node (node (lf 9731940489) (lf 1026943867054456872) (lf 9731940489) (lf 9731940489)) (node (lf 7084410014100092207262) (lf 114361558278224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15369789603) (lf 3408231)) (node (node (lf 4228112407) (lf 8633941017687197483062) (lf 4228112407) (lf 4228112407)) (node (lf 5436416071) (lf 127555160375316) (lf 5436416071) (lf 5436416071)) (lf 131407411765419) (lf 128652189450280)) (node (node (lf 1400875) (lf 8855419042361449857082) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 127556906319946) (lf 14966972619) (lf 14966972619)) (lf 135255098540210) (lf 1035951068658057312))) (node (node (node (lf 106507) (lf 1053954473460580428) (lf 106507) (lf 106507)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (lf 990912328639266970) (lf 3227943)) (node (node (lf 14161240211) (lf 9150404810258172526636) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 6124994647185017716744) (lf 1597507) (lf 1597507)) (lf 128108474179749) (lf 3359091)) (node (node (lf 15100813471) (lf 8265105215404137693238) (lf 15100813471) (lf 15100813471)) (node (lf 1044949476249747592) (lf 1044943975268007958) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906480301) (lf 1035927979182309430)) (node (node (lf 26941055131685) (lf 8043681241621995257920) (lf 26941055131685) (lf 26941055131685)) (lf 132506252353743) (lf 16577781975) (lf 105563585773608))) (node (node (node (lf 112711552966797) (lf 1117015863360159840) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 8486511200076538052698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826911) (lf 3522871)) (node (node (lf 12349259912) (lf 8043681230626878980140) (lf 12349259912) (lf 12349259912)) (node (lf 112713432342723) (lf 7305676339897124077576) (lf 112713432342723) (lf 112713432342723)) (lf 135805726957799) (lf 3473789)) (node (node (lf 12013854883) (lf 8855464076158700388406) (lf 12013854883) (lf 12013854883)) (node (lf 51132458688525) (lf 828759099599880230) (lf 51132458688525) (lf 51132458688525)) (lf 16040943791) (lf 1080966174479351866)) (node (node (lf 1062946280693907596) (lf 8265123235300205346880) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1728595) (lf 16577716415) (lf 1026915283510263852))))))
set_option maxRecDepth 524288 in
private def p18882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121c301427d8d3e1be213cc3fb0caa0fda0e1c2790b6e09f202fc05f0c51018e03181c28da7017c63946cf819a305229bc9dd17bd141602586ce80a70d2c28240438086014a02ac04300a914d62f585368a6717ac29a44d38bd614ca223c5ed088d0c862e184d2820f0184083407580be01d2084c06102110126024832080e3017c03840f1808a03c2077c04501dd01ce02f80728da30f444f045e58b821792148c5ef052111262f68448852717bc14946c1854e2f7226ac5c309a9133e2e184ce89a3170c26846b58dda1b0233ec6ed0cf91abe37686b48d371bec37b46958df61a6a337c6fb0cdd183e372860e8c871b9432146338de618ca0abc6f302ad1a4e34a86928ceb1a5433a46658d2a1992353c6af0d4d1a7e357869e8d9b1b7436646c38dba1b0a34ec6dd0d391ade36e86b68c231c1430846c78e0a1b1a35ec7050d791a2634486d28d5b1a2435646978d121a5a355c6ab0da1183637a860c8beb1c0c2fa46f98e0217d237bc6f90be91b8e37b85f48dbf1bfc2fa46138dfa17d22d8c6e30b61184636f85b0800f184c003460f8c22001a306c60f000d055e3068006816702cc021815698b7035c0228c5a987b11ec61e4c6f8bda31ba2eac5d50bd130be0358c2e985b01ac616437380da0dca042c0670109069e02781a686eb01b41ba41ab809e06aa0d4c04f035106b602781ac83b701ac0ed41d380d6074a0eac06b03a9075e03581d697f301ac5fc41d980d60762197c051065d03de02680f68107019c041408180ce020202dc04b00b52fa60348be8823b01a408e411b80d2046a090c06902410cc6028833086670144199432d80a20cb2610c2ed1841304e01b8c12835f013c0d7415782ae014a638c4c7004919ce36e867298c302d46304655872e303231cc1990ab617e219ac13d008e09c4638410b80c2042a157c639055d071602883348217042c32a81c498f3154c0ff46698ada182232ac6690ca91946379865098ef05d40cc4c55865210da5fdc06b17f51b86025803700b51b3e28f805a8cef001c33b80708d3303441dc80a68cef19dc31646298c5201d2322c6cf0c891a1e34c861e8c7b01ac10a80a686ef01b41bb423f847e029a1bcc06d06f1068e13881a2899b13340cc40898c7a022233bc6e50c2118ce31980888c7318e404446618df61b842d8464f8b3209220d1c0430c9e1aac33081a3000a000c62a464f8086189c32786768c7318e436786868cd71aac3354c758b22303a314c629011118d631a808898cb1904071415798ca055a639c043015601c402a86230c5931c606b80ee83870a3c0e14c6f88ca100424084488dd7013c3754c6d80c6070a635c1b90cc61bba634c2a704560b32341c6fb0d0519a636786688c6319ac355863098bf019c06181f518bd319e0c48268989717942fa86e90df61be2331c6dd0cc51bae10b8c4a8d471bec35146818dda1baa31dc63b01111876163861d0d01190632086f50c41197e372865e98cb1974311c6e50c45318602381b518c1318e382868098c300a4029462b8dea18aa5fec5b10bea2ff436f4c518b6231443584c5f807602020d2c047034918a631986f30c5118de31b8088834b05cc0d2467780a60004077464d8dca193230ac6150ced1926379864898bb1b3c32a4c5b827603ba34cc6f30d31316632c8158823f01a408f4c57811e090a62ac0ef00a61924379861e8cb7055c071865b18a71bd43204c518e0a1b7a627c06b189d1b2637d86c8989f087c0eb4c4d809e088c625c175034d1b6e2c586198c321b6a1aac03906a9048e0348122989315cc302467f8616186e23c84148303186c33f417f82fe06042df46178dd6185c34782c6988f09541334beb8bae2faa345c17b0049187630e868a988b05dc01d819898870b2413a8c418d1619e63828678987f095c1468266987b05840954c3b880630e623d8416986f0a241334c3584ae099a1f4c3e90b3d30ce2e986048d431c143504241853a0a7c12f81d48477090411d80a69863007c01084ca985f061411081d4985b087c0e943fd88f2156c18a839c87e70fcc04983fc98570a741508c2980d605dc10f81d4984f0ac414e443985da10e20a8c3c302a210bc24b4505867e2c6a27ec4fd0a0a16fa612c099013e0092611c5f50d6a1bb437e417b82f205ec2df4c2180a20ef41964c1f8b6616e421a4c1d828e125a60dc08d013605c260cc55f0bf1305e2e985e8982b092405081709827012c064805a9823012c1ab805a981f03341698248887301b41de8372886710e42da8432981b12942fc4c0b894217e21c2c06d05ce0e121aac04b01960d5402d4385870a0ed41b94c098bea0b1c37c86fb0d19301e0cb8191004930162af8c0388fa17e2600c4670bda0d9c5ffc4470bea1a845fec7050ded2fee11081d697f305f40e94bf78b8217942688bf58dd21ace37d86b297e707a42fa86730dba1bfa5f8c55f17df11d42fc444b8bda119c1b3844a97db0f6c1f680a697d70a1c2f44be981be0472422c845054620c2402c845054e20125f3c407081200925f2c22f0b192f8e2f7824f05560a8c14841af82fa08740d749f588ca17b42408401088d2786234838093bb277421e843f13c127764ee844113e92f865f089450882257a5f0c43d087e25225efc9fd141a10ec4f34bdd845e07a25edc1a103712f661e783d514b9) (ReplayFast.packedGroup 6 0x6c0d3872b03c606740d0877b0a0a14643bc819903162bc459280ab169601a45b0806d16ee1dec2c3870700ba04ec2b983af16f1078e3a3806d00ce002c035801b16fa2c9c5c481e103c62dfc5b585950b32066426f839f17162e1c1be87708bd316d42f44445888a138403380691a821ca2698c51b09c531262e784b717f92e762ec8c4896c70aa430247218316135238ec4b30b862ff238bc58f07f51c462de826689c30a2460b44459ab6111438843a188ea0e82222cd5509c2356c69587210e3a33fc2e582a50b8217bc14484451a921c5a222c2a50b8217bc036806b00d2154439281c10bca2d8c5ce86e9088a1a6a1f0c3e1095d19362a6864c8e4f15542fc44e180ce01a46988d5505123564005801b09c2066413544e19a561c7423282a50b8217bc37186a1049e01b40358bcd0e4a0a4427084790e4e1c5c38d89f586ce27d2270cc370bf216f413584e10835356e03380691a6135666a78710995b32b43044d57898215ec2a54d5580ce01a46aa847b0e193556097870c8743155c1d04d4380ce01ac2ae8d429aa712d46a8c5cb17ed34e6033806b047a34e26a7c06700d2350623d812e98ab019c0348d408d57172c2f2463b8bbe31522b3c47319ad0ebe1d785670d5618ea3afc5cb0b8e1d7a1d0c06d00ce0f941d04d4d8b96352e2e08c4a9a93119c6254d4188ee059c0964d2d86ce111a695c06d00d211b42ea4535896a07041b385348bab101422f40199a5a34ac00c809501ee1754146872889f713ec2df45d58baa1ca269cc55903fd1a1636686848db71b6c36f4d2d9a5634b400c809501ee34e43938d409a8f1b7c35b84ce9a87065410047278552118c2fb806700d61c442e582ab0e2a176c30285611a8e1c340ff8d4304521c9c33bc6770bc9351e2e585c10bde0a946254d458dd217926a0cd2b1a5a03ac6a087109a8717dc033806b047a07fa148c5ef054a0a426a0c5cb049e09d40c086f10bc91936036806b0c9934fe2dd82689a7b12d42684d3b8bde0a4269cc0950032335c07b4d3783021bc269ac487095134ce1fd83a09a63058c0944d2f80ce01a423b8165025934ae00c80951a5534b600c80950e2634ae61d80f6885b1acc34d85ab09a106a610e817d03510a460e086e318c60a420c1c183030a16fa1d6c5bf030a0a82177c0cd05a6090a032c065075a18ca0e2c42d05de0712694c145014d0e2623a83890bf1349e0668147014d34961e283329a4708540f78d2182ee074a68cc1451a31347e25a8bf69a3b13545facbf50bc9345615382c898db01346364b1d896a0c8257ecd15014e01a41504ac9854e08bc60446778b160b8e30c86ee808b0114032853115922c7457e8adb015e00b40f082e302e6034c33b4d1b8a9615441b94c6d80a210ca318c1e100e218c46364d1984320afa68bc219048532360558027094632341fa4d1580d6087c0534d138692344663280548c1b18343104d0f807e0092686c14901b203da1dec3c306650bb61de82ec9a17052c14b821f057d342615481bf0535341e0fc824b81860212122c24b01220912682c47d00fe04c267bc16d08e633da681c4b309a1340623b84a899ff11cc2fc4cfd88e6105267dc40b08b533e62a685f885db0bb41974cf7895e12a416e8c7d05b133d62aa85a099e71b7c30c858c99e316ec2744cef851217a2676c46d080a105a675c405083533a60ca826899cf14942714ce584ae09a2671c28904d533861878cdf8806106266ec30f0839336e1f584ae99b31b7c366853499af100c20b4cd5862a13a2669c1cd0541334625d8542999f11bc1b68458999b11c408a845a999712fc25e80249993101422c4cc788d617e237bc4750ded08fe11c823e998b15e405344a78776129a661c1cd0a891a7634e86a49983095c14d4cbf847a167a65ec17703a932ee03283af0c6532e6237845e996f00f40414c87819e321a65ac4c10a851a1e23b8130809300ac19e80490d0e01525d4c34306922ea2659c035010532c60a480d9023532be22a8be88943113c2508cad892e32ae2ed86049953037412b811a9823032401c8c1081670b0c09b80b281df04fc13880ee98e3066412c8266979b153c5e6411f8236047c06f84588a17132463845098a12142c2df44cb899616fa653c067025d329623d85f89947177430142f185e20bbc2df4127872a049c0414ca1824e17e264fc3b7065d32762bb86029937086406682d10485099612a82648c9f03443274c998786071264bc5db090e181a64ac5510a91324e62082c6980715446014c918afa180a647c4bb09c5199e2a6864d8ada151a19ac6670c9a0cd2646c37b00e5165e2cb85f8991703341fa83f70b2e3032644cc0d07e9321e2518170990b054c15f4c8388f217e2640c28f027a041a63fc1f70a9216ec1334c7d8432054c34c4bd18aae300a5e6c4bb0a911c0e5e6870317a1305660a80e284f3164c13c4c7b876e0fd213cc0c104f1164e2c985f883f707ec2fc4c7380460c7262cc0f1182b192431f4bdf8c66316237fc6ff057d2f7617281c493c3095c150470585ba0afa381c2e5065d1c0615f85db0dff089c30146fd8bb6180a37dc3e30b411bde2a885f88deb156c60146f380e218b432180e28ddb03141c980848dcb17d434982c885d711d40b842e985d60ba42df46dd807607ec1cd80848cab0afc11386298bb6)) (q (ReplayFast.packedGroup 6 0xe6458b8345162100c60258051009a2b8c069813b01e2192c629805f158a0394019803116222bcc07e808d0dba328202fc04b00a2013457180d3010e2bac09d8c5900bd021e016804b00a2013457180d3009e2be404e809b0026048c072863f0c86192431680ef01e22c3c0438135052e01c45768aff03ba07841778b04808b0fec0258051009a2b8c58483370d5a1dec58b805308420d1458c80451621017e01680e4808b11cc257804f00a2012c57c804d15c6027400480150bf2165426e8b050e2608245f8855107120e6c02f81d5162a2b1409f8aff161e078430080450e9d017e0258051162e02740208009002a12bc2fc859509ba2c1438980bd17e20dec2a883890736075458a8ac515fe0e9c016805e8ef71ab43bd87cf8096013407e477b809601440268ae30946108458c474b8b72106a356c43b087e18e62eb87c48b2b16546074139809a012c09c814115b9166626f81988907120c044451583822f8a241c6ad09050fee1fd847307f60cdc2cc809f011a11e41fa43fb8b320fec1a183fb066e0144027851506921f3c5c8451580a2013459b8acd07f60cdc02885150f9e2ea228ac3fb036a145423f8c6d083f108439843fb8a2a2b3419b83fb0f9e2b5a1fdc59308fe31b419b809f013a0234028804d0096002400a83f7083e2c1457184210bf2157c2a883970e9607541fd8ac4883f023419b809f07ee11fc025841f06761f3c581804b18da027400480150bf2157c2a883970e96075456183fb8c722b2a143c337013e02341fd87ad0b0e11043db82870ef52b3619b8051009616645668ad306761f3c5684acd8686166404e8051009a012c5a08b4901fa0b4c327459980a22b341a18598959b01440258acd15a508361a48bca834b08340d247cf8bf20e4604f808d07221f3c1fb4aef845206d43d94adb837e2f8a0d1c13f03452b5e028804b15ab2c6c19d8b12959f15642fc4acb83c2079c577405f83c2017a3b4c5dd0ed11e06028804f0f022e4a3e9c34b16f51c5e1a58bd48a2b1c5c028804b15a614542ccc34b1689145602580510e2e2d1c0268515094603f228ac7d30e2e1454025805115a6013c59c8337013e02341fd859915962cf238bc3430e2d2b2e0da87348e2f012c56c87d300962b5c5658acf066e1c5c5664acf809a012c56a80fc8e2f012c0278acf00a2013438b8adb09e61efc2ef85170b7210da595c6110dcd2b562518acd867e2b52565c04b15ae013456587d316562b3419f842315aa128c3d64b2b809601340aa80fc964f16e42d984368eef1ddc57d4b258b260fea558c4b3099d14560288b488a2314542d98510955311e466b4aa788c6164a3e9c5d7088210ec3bf87b68fa30db42a147cf802e00242ab855506391dce2ec87728eff176c3bf47c788da17e2306c60d00a91ed611e82dc8ef71ed428e877a8bcf174c2f345d7851a305a142c5d7050a1d4a024c2e100911ece028804f00962be45b681b717011e06028804f00960cfc1a58af88eff01440268403086d1df63ad87bf03421cd23bdc7b30eae06843984779813e02341fd855707e91dde0d88b068ee7014402785730a291dc60f782428edb0ac416d4769809e013415c825d04fd1d7e0da81b316e11d4e027804d04aa09ea3a3c051009e12e42894717813e023438b41c3809e013415981c28e8b10fc21e872d07d61cd23a0c13b027a310a335c867087a21da32bc011002e0074011863197ce1062317c3c5065d1156260854a840f0b9c1b941078bba1812002c4550245000e0bf81a680030a3c0f08003020e000400282068007195c62e866b0c5e018c0018070840f081c318473f817e016a17ac3c10a760bd41ba416d809a012c0b680fc8e771ba435984ce8e7315cc395c5d90c051c4e20b841d0e0f101c18e46b9896a133a282c283188d0bee17d84ce89c312e469844458d3e1ae21d7c25b04d109f6234827d0da10e7e2b184b709a5079618183130049078e153818b045607b20cec289182e002c69c819d1a8614a20cec0970036069c0058d39051206743b4874103c61f420cec00b1a720a24036806700d607940ce839f179a154c2a4873903fe08042a384b1045206242b0858b06fa13421cfc73b0132025c39f85850ac62f120cec75f001634e41448099012e01b4035819d17422efc2f286e90d660e7c2c287cf0a622f121cfc06d00ce01ac5e685530a921f1c10084b1031213420cec0970036069c0058d39051202640f1819d073e16120cec0970036069c0f1819d17890e7e0ce806d00ce01ac5e685530eba07fc10082290312162c681837d8d5e1b620cec06d00d615842b1819d0ecd079604b801b034e0a243e9876d0e8a078e0d08b8c833b154c2a3410b9ab61c4a02ec2f90831002e22284e10f02002c14487530b9600640ce82a90bca01742e585c100d601a437486e70cf2078c34d85ed0b5a17ac5588aa7155209cc10681730276035c08541e38efe1d1c04b808b00ce01ac3958247045a2cac0f28b9a833b1114005877f05121d4c3a38019012e022c00d81e30e55017602e819d0eed078e11681a7048e2d4c5bf82711745002e144844509c21e042e087530e8e002c0f187770d560174374837d0d36019c0358ba103ca2cc21bec5eb0c9a1df20f1c445033b3154389405d88ca34ac3b9400b851211143a387530032025c04580670016) (q (ReplayFast.packedGroup 6 0x6fc6604b79881a1cea171c2e30b192dde0cb826896e700f40974b71845e162a36ac6bd0da90906158824096db0efc1ba4b0982062c225b0c55519cd2d7e2bb83dd0b352d762ed8b2496b708ac1634b0f812a2c3a3c7c06700da022c04c8d3284bf30fc58a831b061e0c2423d8257169609a40c8825f00621e5c3d08cd7087a1e3a5aac4b70ac614ca5a9c14502552d46034806b053d2d36201873a84bf097c012811113d5097e12f826100492d2e0348ca69693058409880bf01f9090614f829d00d616dc120474f8e9e2c925a3c2b105b12d162f685eb1519280e2f685eb14052d062f685eb12dd254e234846512a50e961d283a2967308540ea42418562090414f8b3784421812599c5c90b96257a598c0a5092d129614d84a50b7d2c96158860696471b8c350844a96330f441e68a30962f30ec5134b1588f6107220ac3ff08292c46289850f078b0f141964b0f8142054c120496b92d6119c4aa46718ce21a3c16382cd0552055414d8131037e01bc0f542cb845e19c434786c103da06fc037829b02620aa40aa82ca961305540954ad188d2217a30ac61515a12946234846514a12c162328870944f10f42208a26949b11a42328a4c94bb2c14233846514b92c16541846914a92c0e43f846510e927fe3408a6893d70a8414e821f03a927a64f489eb08ce27fa4f4c46508d227a257fca5708ce29f257cc83b08ca20f2579c0a302392bbe17c841a95db0be456e4aeb8aaa12e428c84e295cb218c234887e95c721dc234885c95c320f4234883695bf156465f46178c2e179256ecbf50d712b5e0d38516907320e41bb4ad383162fda568c2b108412b3625985c717ed2b2e1f2859a958b174c3014ac38b9e170c6254a698b8e179241cc0a50126090c3bc47d3896216fa3d9c03b01051e0e11481fc8f0306c4163477b846e080a3bcc3b50782167a3a7c5b7184d108621086068e8f10045fe474580621e5a39fc5eb096a1cf661184d08e77176c2df47338bbe145a398ca81087a29a21d2c379076a0e92365c6cb0d5e1ae2397c441087e29b238cc0310f051c5e2e58c4a8e270ae42ee860a8e07176425c85168df7176428b4149881e009206cc14901b2047230ac2b10c291b4e08e829c8d5b12cc6a34621896e1882327c02504c2192e20785be8c831a4c1634627861a13a21adc3e30a4a0c341ad46218bd6336230fc17d043a076a30ac6090c0e176419f45998ba6181a000c20b0001039e01980e68943053425042d3819a0b4a09dc3c9027508361a1820c8b2b05946804585805a01c2107c5570df5018e10780628a47009c3694209807e08220a3c147190d13762a78cd0800b053400244d7806a1cfa262c14d195d129629e8c2e894708745fc443186ee0dd420282e7083510862db829a883f08a416d43fb8d5e1342159c2b3020d0fde0c58d02874f085c0d642d385a605c21ccc17503550e4e25d854f09c90e4668d85448713095c14e433f8782088429f85848677176c205848d08610bae2468cfa859f0a8c41c428788e6105a09dc34102750326064824884f30a840f78c2a80a709e40298b1e84f30d0c38b40df86fa162a002c0df000908de05f8cb2841307bc26f81e782ee06620d1c4c50049050665182be824f1544263836b0a8503c618e833700aa190407440e5848615641244043805202d4021405f8b8e12cc39d85e4806300c4022805f068601340258337009e2b7c19f833b15ca2b84573839119fe1dfc3568286817b11f40984087824a020a03ac55b17dd01962ec874680bf00c421180650efe1eb4220805f00890196018842300a20134032848708650196026804b01fa059438c405f851a1eda022c04d008900c60268031008b012c07f40318f9e00c419b809f011a01440268017001202f4043805f16aa0d2c5d58baf024e0fd418e84a30ace137c5d68045083d017e19b80870f9e0fec018802900ea034c032805f01ca068a02fc051066e027c046805f0e2e03c4644406580ea02d419b809f011a0144027804102821c5c59981e7172a2f4c1048c610c3e18843158c8d00ca2f5a0f3cced0709050603a80d3017a00a419b814103471e046328c608283027c04680170012049c1fa83f7063a159c29184df008a1cc43a28742824f0e4404f808d071e303459240658282019203ac0b50052014419b804f009a002400a8b51036a0d2c5ae804316be1884313862b0c2a0394591812706f601d40ee81e70b322d32093c04d00a2013c5a88209013e023400b800907ee0c742c384df046e079c5a640e5813e0234004812704f1021e3e7803100a2021c072413f845e0a9c1664087810e129420e4087817a0cdc3bc8087059e0144027804d175202d41a48b5b17222f1c0da82090345021e19b809f011a303404383f4817b02f404e859501e104ee5e5834717a903c619b80510e2e0e4410640bd80a20cdc04f80bd01e2322c38b40f185a602746078c750c9e0cdc04f8051002e00243c080e505f20c7467684df0a32135c1b987d30a8606cc39e872f0e660d9c1a5870281cb0d2c1a48bc8817b0b4c043c5f90136023423e82ea80bf1c5c1c9820c808b2bbc02887b303662dca018c05100960fec584804500960144026809b002633b402f8ac500622bac08e812501f900c6025805119da017c562808d001200c404180810abe17e4028804b072a) (ReplayFast.packedGroup 6 0x3c601480f085c717ac624413382661d0215bc1ef18fd0ad601b868a846b170c216410588ce184a065cc87019612241dd83db0c522b14650894c8197032c082828d1315041664382b5127e041464b8965191a26242e483c9113608cc102c2e30bc90416632810508e612a2082c2b5127e305c4c482a907da262c2e082b7190e0f2424c87670eca1d843b1847f090a121c245896f168225940538401040a0aec49a82a3020a25645d588db0abe302a082c2a308ce1be42fa8c090d4e1a4c11a8449088e0b24082836517bd305e1f6898b191a321a1f6c28d01950ade0658c8707da25341468c6113150ad614480cb990e31943b3876318ea0ad460b894d07b6032c16c42b5992e18a415b82b50776029c06882dc982f305c650c98b087e2592065cc590196040263acc171316321c63a8c8d87d62534630cc65087e3182645c7390ae62e7428c8c7d0b39322652a8b9c98eb305c4c58c6518ea1b6434085e50b9231864b28c611a6931d649f8c870792262463a858c990f319423984ae894f051411384a698eb08cc44d44a782d6129c0534c6582ca206a120c6050442090414f80dd023915de2bb8cc498c311dc40d4c5d85ae086e10d8d2698b30adc15a80a698af151425185168747019c03683a298ab01a4036845e98a70aac1634c4b817e02125d6c4bd0612138a096c08f02c204b2000c0af000117862f08512956f0c6c55b45758ad615d40ed4ba98286048a2b8c5711722167a5d3c1c103d12e6e02d80fc86ff0dfc26941df83be0b1a4d4c309080e106a4d3c9a71372119c4d449a788ca11a44d34b338ad61512325c1771665177e2ef864a825b048c0964b3780da2cda5c9c08d013a090a5b5c0a516d52e4610a821b0a892e3610a81d296ff023c5d44b6d8142315a5b5c09304850fd61fa859e96b7052c0914b3785ce0092599c0a503a5080e11e820285e70bcc1b94b23854e2d6a532c3c3065d0d1e1a381bc822711c4209811314ca2db422f4a6588e2299422d837502263092587cb010b7d2bc6363853294db0b94580475f94da2bc43af8b6a961b15242b881d29603096412d8024956f0c2457b46ed807a1bb2536cab714d92b9e1dc83f4884f2b9c2138b1a95ef0ebc134825900492ade0db81b115ed29f65868ba7036a2e3253cc47b17ce105a0adc131025e056c0914a73832a080a536cb7f0ebe2c02532c47108b1296e55b8cf294370f5458c8a1a94af17f42df49178bbe143a485cd0d01f90e5e08a84770bf2242c25783970261242e0b2811485f712d417d49099a1a04aa45dc477061610723a4c0310e910f7e1ef83f115f91aa6158829a8d4b121c39c4595890e165206fc18b01bd04360868b0e8ce311dc2fc45ff98a2340a165c2bd021a0a7212fc2bb0af21812120c2bb166e0a6a08ac2570596045412f8b9b14fa11ec5498917187e2a542e08269082e335c61583ff0b6a29ac0818241087e281c51a82a7179619c452b41158596097c08a8c3f153a10f461d8a72822b095c08a8b9b12150fee11588ba822b095c1fd847b022a17042f582cb04be09a40c48c3b0bfe1a94232843d13ee242434d86df116a1a34339822b18d207b40aa806f02611a9661d843d14c917fe21e89f7054e24221fdc4050bfd04561658c3f04be095c1348c2b022a2a140868103031224741fd88c7142208ac1538c3b14ea31bc35286a90ce61a4c0f48d09058d0b2e12b82ca941b08ec16e4241856209045928b910c0925762338a5a8ce317ac2338b228987177c2df81a38986068a20ac2f908290b2e33882cb12ba11ec1348cd7083a062453682f90b9234724aec67108f612d466b826903120b2c2828b3317ed24362e58716921709a4615810d07f51cfe182841a8e6300fc18e8023033119c61658c3f04d230ac08a810d031211ec48c8a9907f6230c50682a70ce11c5e25a8ad28d970be420e42cb84d230ac086811507f60b2c13481890d9617b4232843d0a0a30ec38b890b1aa6235a38bc5c30e6227ec4b282a70e2d1cc60c484b51aa2170c5d6893a8d970b2c1348c2b022a06242828c3b0e6230ec68f85c90b962572165c2691856045408682cb07f72e4c158817705350b2e61f8269185604545a281030b860b2c5468a15124a119415386e30d4231bc61d8a78859712d461f8269185604540c4847b0e7e17cc2328469140a245436583fb05951cfe25a8c3f04d230ac08a81030312170c268873f0d621a846258c6f187627f4153890c9897281415389149887172c68e4bf9845e185a52ac5730e72167463e859a8d972a3c5e88a548d2f1b2c60742fd8d2e0bf234ec257186d02ce0da80b28bff04541c48257075a17fc66643818d3a0e0206fc23301be34f2338c22b17f219c2617c59917a6125a05ec07d0179308e119858a981f12d429943ad875a27aa606c5eb18461ae2488c5ed0bd624425d5c22f17ca2eac1634bf98d5e34f21bec37d0b192a2e2f685eb1515248e119892297eb12dc2e7856317af068427b4bd398660f1c2cc4bcb86162c525e4c3bf092d175623d81150ba9126e24d8380978f0ba418e4bc5880217445fe4bbf8b861cfa5d6c2a70e7d2e6e08a8b9a975718643484ba981460fd25c9c2b119822e4c0ea4b7b85522dec0f44ba384562f6a5cdcc2b04d12e4e052822119592e460868b89878e125a5c3c5d90c092df6351844a96f7)))) (q (q (ReplayFast.packedGroup 6 0x1672145c28b05622f4c2cc853318650a6614c84c5094914ce62e8b468a4b0a8c1558be3058e06fc3c1452182a6125a27ac5ef05463022279c2b105ad13c61528ba689df0b1c13bc56116c505fe2df851702fe09da276c00f18e509de1118277034d134e1518c52894315cc28c85551916166a10dc3c70435120e2ed84950c0d116e1e383bf196911362ec857b0a1d041e0d08106836706cc3bb8af4836711340da81b316e911365b781b7170506c60d88afa889311ac23b811c806b00d46254447880234b21f6c4c107d910de23d841a884f15ac65a43b78b9e06840e14333876e0cca212cbe3055618721fcc47908390ee60da8b288763060c0e9437f8c8603a21adc3bf040d01560c18c2c804f009c02a433d8b9617244a240db81b603da10ec00d04390a4e127829285c318f466042b3829a046a10ec021063900be017807282fb05f410e81a68377153c0dd422588d6121422d41ad844a06b2140cb0104cd09be2ed8603091a094e1df837284a316f42db8434848f1de42b7854284630a04623420f807e2cda0a1c1430235075e0bf81aa830b075c0e981850a85080e0148d12837712ec2a241b98ada16720cfc56d0a8904e626084e0820f093c1394085867a2f3a041c30f16c101960c48d0280571cd431c82470f7e171c032808501061e1c2f286ef0dce198c33c802b04521644083875b0efa2f6c0e1818919ca1dd2083c5c70bca1bc43498106805700ac3b480650272020c3c3819f0ab21dd42f782a30b3e019404282470f7e171c2f286810b822a9c309402b833e01940428139048e1efc2e380830bca1b9c33c87870ab21d6c3be81c30eea00ac15486050c12167c2db859307720a72015c2470f7e171c04187870bca1b9c33c875b0efa1bbc36180310f2e019404285250f7a12cc27c86e90cc61acc385804104e6094c128802b03120aca015c321037606e4170802b046218320e1c24f055609ca0cfc0310f2e019404285250f7a04e412387bf0b8e179437485610ab2067c2b687c08107019404280830ac204e411e8559048e1efc01887970a4a1ef425985c70ada1f040cf86bf09ee070c3be419f8d661b24681819f181d020e09c806500621e5c56f83e300621e5c03280850a4a1ef409c8559048e1efc25985c7011a00245fb81890bf2080c23d8082833f06240df81fc8273091c3df80310f2e019404285250f7a12cc2e38ad30e99021612387bf0b8e35140188797048e1efc032808d00121b2404281390ab208f4137820f0ac215b43d387c1096e14cc26981bf06ce07f40ff87b903f611c40414139810a019435980310f2e091c3df809f00a2013c02580170e9a0fdc3de855506b61e9c0e1877d0e3e17e423887b906e62e5c1b387c10ada1372042c0650d9200c43cb82470f7e170404e808d00a2013c00487870272090c3a6820f054e08ac3d3808509422e0c5d78abb165a15842b684ef0d360dfc3e04139848e1efc2e385e50de21a4c37786c30f0e01943858051009e0134025804107f215842b687c1096e13dc27a877d033e1da42ee87750546095413f82a90c020b1c1648231036a05545908139084e0ec424143f980ca156412387bf0b8e179437886930dce19e437786630f0e16742cd8229020e1d6c3be8bdb031217e415982a9055618143ba85b7053a0ee430442b384e60a161268268820f1da408387750552111a137c559047a1672123c06500621e5c28f877280cb091c03285e70f890196032875b05661f0a032c24700ca1ef41378051009e0a142f083f90f89091e137824709fe10943ad82830ea510963e1826f00621e5c29087c5056701943de82470ac2172c2f286ef0c32162c119878705121f0c12385610bca1bbc30c858b04521ba4359826f009e012c3af81891a7a15ec3e0406584de019428d874480cb0194137c6390f861efc12385610b8e1794377861904de308c3c3426f8f861efc2e382470bca1b9c33c86ef0c321b0c2b081c30eb61df427b85af04e60aa414482d70452162a123c639086e1f0c04f809b009e17042f184490f7e171c2f286e90dde1b9c361867905661d6c3be84f10ac61f041238273049a093c3ba82b1184e32b45c7860908ae137429442478f86158c3e0843705661d6c04f809b055218146558cad0c1216cc3d682470aa617e42268542848f1f0c04e808d00a2013c02682470e9a08b45c08b4f155613b4212826f0cc113c6159877d0eb61efc04f809b009e2e6427b85290b5e12dc13987c1055213742a78cad0c1211342fc44e18aa6330a224c0310f2e013c02885110a361ef437d83f989820fe43e04437809e014421b87030df613043e087bd0a2200c43cb85210f8a0fe601887970b72027c0468051009a012c59387ad0cfe17241fc8448886f1f0c3c38233011a0274124809f01360144027804d0f7e1284270877d0bae1f14294852d0b8e179437886930ed217743ba82a3058e0aa4305827f0b7a10dc24b830f06c9138631c87bf0f86023404e8249009e1e1c1198b850ac61f040288b8109e201345a784a1013e005c2f185290a5a179421184dd0976153c37787ad0cc631b424681b906e6062431344a180a2013c5d98baf09e62e0a224cadd05f20d62223c2a3058d070e14081c2885b0c3c27043b9877212821f6c54d16650f8623a83e087b7156c66a43c9815a16121b2c46d19d5) (ReplayFast.packedGroup 6 0x7745ac81f703de08045cf8b8b026a018c5da40cd96862cbc01680c316b2034c61a8129174a033410b8b8b026a2ed460a80ee826b05141688219057e09542ee827a82532d0c597802d16b230d40948177094634846168b8b01422ed4138813516ca034c60a8c5a826b03ac654826682532cbc5cf81e1015e2d0c0168b5901a61bca063c0eb007602cc04040c396862d645b480eb186a311c13582670b7a16dc0618067165d030e09a80d3157e2b0401680ad01c6196c0618643058218b432e807100e605640ee87bf08d2031c60440eb84ce039e2de8c38818704dc06980e30cb618fc1618649174a03bc3758b8a817f04a4098847116b502ce61a8b430122023c06180c1017e2e945b48b0b0052311c13385bd0b6e000c5c580b30e0a2ed2033c0d30076019c075804b09ae08dc19b837b05020b7c17f8bb90066039c17e864681d703ac07f40e980c200cc073863f0ca2055c0748173171503a6626817d176a32045cf40c781a602bc01680e30c7e190c324862d00e207845cf84a300aa2e2c0778bb48087311c135818d1686077419b80c7161600a407481dd066e031c58580290c861914316862500862cbc05580708087077419b80c7161607d45d281ab0085031e26b80c7165e2da41e4802d06fe18b20d5c1b517822e2c0d5850706862eea3dec7bd0a2d126e6008367093529462e18c0c8ee7147c3b94a1b8af632d24f0c1450905031e06386e093a71fb4119888e939b274c02f89cc922f2994593487d88d221f2149c2ab05250bae205848d05d6176c658843485eb0bd422c445f8ada18720c1c5b70b7a060a1c8c57b0721046e08d845e870312041e683808a331204223c3d107010eee06783ba86d3300c48b401d8a320072159c36905650a2e2338446836f19fc14541b1836e06c2123c54d048d044e00f81128ee71dcc5ce4001827a00024dec1f118891cfe23c873e889b130422640278156009a0cfc54d033d26262368cc892df153c64745938bb6164a213c54d084d090615d8240856b012c15a495d8a9a2c32089c00d02251dce3b98a548ae315342b8474d818232da043c0c1010d115e22b874c92b300f4173838b0639253663384d4928b11e460c493f8b8633ca49ac5591949245e602811489f3174418f84b3034213e246dc5cf020d226e2478c9c8fe70d845ee835e8e270c4420c40db81b6105a2f0c4770bc10eee1dd82308c3f0a8c6a5456b83422e52248c4af06aa03f222ec4910ad6117422c814b0b6a182a08fc0a7091e15f408f856b8bee114208fc45d08b2047c2da85b9164a1c4c3058d0b0a9506a62ce8a7d035215ac30f47f18b7a101c2048c0704d1086e158821b164914fe2a7853e8fa312342058cce8f8b1b6435a84c48bd317a461c45b1896617342d8450398b2120c2bb41ad8a0606b23e1c5d909121604301421b85b20b5c10d86048f831efc3f982a30fe11efe15382a5104105360288a6c8237046c090814d08b11ef6178832c8447088c64247bb8bb2181a37fc6ff0c0d0ed61da8372866b00ec097406382e60cd403147b983822d523d6c6130b56133a2f3c1070bce13123d4cccb032a1d023d3c19515ed1e961268c668f2f06543c7c5f7156e33c413447878ada32aa3c1ca1b1632294a3bec5510fa1076601181d303b2088409347798bb2174c295477786da199a28ec51d19111dd600f800d033116261e885888ee3065c67247698ada18123b3c5e5046631aa3b2c56b02711d8e2ac823d0b41139e69f84e68ec316f45bb461b862e186a3afc5ab17ed069e2608011001e145c0d3817d014a0e423adcbb717420a3c5b3475383263392256c16b09591d360a68bc88e9708f416b4527898212ec293438188ce0d9c1c084468b231c7c2c880a686170c2c1fc4745861e10642dc8b608e8315742744735832609a2182c02517ce0c1421b466d8aa2157c08a46378ac612dc3364231844e34a210bc2170dd608c41214215842a1dc2100c17d0dd6080229fc4bb09d113fe2fe853d0b7d114630185b30a8510961bd843887830eac109863683b70a8c21241838306076a1bbc4c10a7e143a1bac2f1065d0ba61748d0e867f08841e0853f067e0dd41bb802308a22b3c0ea44fb89fe13ea399c5eb0bda17bc4de471f89123272079c0f301c11c2e150814b0535057e0af84ac8dfb057c25443b9965a0ee456346db967e2b640da8b3a81bb037408d450d8546208a19cc2a70fe902661a08339162500e601c805a803b02642aa84b90ae6176400e850c813312e42b985d901321432132c18905060992362c2a3049e0aac69d46a7854a070411784248747156c1d145978aaa33fa1d1c479062a0e8a1c7c47319b90d361a687a908ca1e921a6c46708d21eea04cc08b15d615542cd859d069a31ec1c78596803b026400e85730c52166c1f5832c8c430704310445580da01ac22a466d89e20704578866c8d17156c3c7830d074519fe035806913c10f6e23c83150e960f6a159c021082232e415984588c7b20a4232882a8c7329444ae8a80897f01ac0368bcc831f12fc0c783da8c4f2c1443d461d891a1bf2306c5c10db5111669c800a87070e0c22284d48bcf060436245e182ce12a22d7cc51099d164e2498c9c8b230fc42b74585818a02fc1af456f82d612ba194c9170e660ca42974533839a07440cc44c58b9e2f5a252c1ad074e)) (q (ReplayFast.packedGroup 6 0x22c3a485cb0bc6027c04e809b002600542f286f10d262c8c15482ab0ede2e7466083890a561c9c0ea84490cd21e1c2278496805700c4004872d002e1d542e5808b0bc6156401580418bca1ba437886b30d061a4c02080498a4a33943b740418062022c0c481950f3214ac69e879d0eca0fb456d876e8057156401887550b96013c02581b3031206543cc85e50dd21acc69e81b90f39005e00480310f3e1d542e585e3011602740468051009e012c00b87990e5a14bc124823303662ebc5c18b07040a06241d481a1016e012468e4017801200c400b879e804f17b40824017811600c400487550e5a1aac11986e90dde1bc433786630c321a4c00b8ce509a61dba00bc08b046600c43848041031206540de8749054e07b45b88be5164602c401382ad0c460f02004c009061e04ec3e7400982520624022809d011a005c004801503320a3401587430f961f3c185877f02761edc17c813d04921f5c085811909aa1aec35986650dae06f42c680b701e104f604d808d0ab204f2015c009002a04a40cc802b0ab2026c04687cf027b33fc6528170805700ac2e581290312027404682490f9e0c2c3bf813b05f204f468e87c8827b0be42e5808b002e002468e87ab0f5e1cdc35582330dde081408c866307a603c40de413b962a033460d412981ce026c046804d009603f40b880e981d20a1a073c0e704d1042e022808b051a042c3eb41218aba19c208cc051009a2cd42118b3c821708cc3a1402b8e1e00ac025804d02ca03f2015c02b0efe1d5a015c045005610f4146876a81ff0a8c14940998a663302045c5d70f161dfc3c285c90bca1ba4359871901160a1c2de80cd071e0be44a687888117175c3bf802b0f1610f43c2408588e6336a035c5c30d5900ce2028be880330ac45a8821a80170a94403400381322c7c0428bd4800330dc2dd85b70b7a0a246238ce3186a30e420c84170bee11e4022800100d6022c04b8019001604f4001819d01fe304428983510dc100066718c370b7a106401f841708f20a2461a8c3904b633b40908287000216dc67781190252083c0128309021600ca080c5430a9208841d840338bee00fc2dd81990a5e04042a182b70afa00ca080c10105ae348c3ad4101827604f460982d1020104f616e874d03fd04ee10f8182821700fc0cc87b50e96042c0b483bb15ce180a085c7b50e9a055a000c289186a042c000816d19ed000661b85bd0002106204cc13b01322c6a09ac135133a0f444d14135879a0f544d64001826a0a2461a810b186e16dc6778ce30312096c2dd85bd02320be401f814d027a06540a1801706021cfc0a289cf115226944d78469079a0e0c03781490001055e11e85590ec62b7c0ff85750a5505261f98355047a1ed43a5855903fe0eec0d4817f0a5505161448c3519c604646238c370b7a16dc12d810b007e04f40a18301032a0be40c481451256310c4d04145888204d209ecce3007e04d41448c35021630dc2db825b0b7a046409e8143186e16dc6778289186a0c0418489a10882273a0a1c025056a013407f413d99c6046401f84cc826b046409a82f919c606241448c35186e096c0158c47021600fc0128309138616dc67789c909aa1adc37786ab126104d661b85bd083104a63898281060218c208cc259186d041e36a858a81f3176c12f8cab0b36167430182bd0d3103be2818c59195503ae15581071a6e29a2074c5bd04d1038e33a84f081c3114c1df82f281bb02cc06ac22b0466249a069c233045e1f6a066c4730839031e5f3841a817316fc20980b8818718ec20681488173104401240b5931a285c15589da8167233c449822f115502be30384a7095102b60518372815711a43f3407387e2167a038c5530992072c2a24063839a31e2030c87d10c1016e08c841301c1011e0a5829501b9010e4a48977063e257a019c2d705ba05a41184029922e307a003c371023d00065a180eb186a018c6588b6501aa0134623826b04ce00640bc825b00022e9462f8d230dd62cbc5cf8b8b005a05cc023802900662c2c00382df004a00fc1018bb8800f0354030800680672d0c03180eb186a32c45b2806101aa311c1358267003200045d28c5f165e1bac5c58d23173e05cc023803304b605e42db85bd009a00dc60982b518e20b7c0f280e9177100a60568028806700b402681dd03262c0416f860f0c5a01c41e48029815600ca000c26704d6018c61a8c47003203ac6588b65009a2d0c0008bb50086064c6268b0117160b7c01480af016a02e4019c073161500a60758b43005a00a40198b2f16162ee405987b305fe016a057c04703ba03540308067165e07c45cf8173000f001c32280e280e703e45b4406781aa1bca021c26700c600045da85b70b7a09ac5a180eb186a32c45b280d5018e01545978b9f005a02bc0f086f2800309ac5a180eb186a018c6588b6501aa0184105813d0086031c597802d015e00045cf84a31a422e2c11080471786038c31f86430ca218cc65d862d02120ecc5de8073088610945dd404384d603ac61a80631686010c6588b65027a0aa411480d500ce2c2c07c8b6905aa02e416188210cb60a3c0168b9f03e22cba033c0d5005202d4688406381d62d0c5ac806300ce09aa031c26b16862cbc0168b5901a603340ee8063174a02bc3794063818603ac61a80cd04ce096c0a18b65188e) (q (ReplayFast.packedGroup 6 0x1e00480a50126028c003408d8ada1214025808d0cd216d42ee819f1a160892096c4b30b9a17fa03bc47d00ee04b2094c5b70b7609643b48c2d033d049e23a83e50aae15b409386290b36167c0948489065a14ac3bc81378982315a094c56d095619a430185dd1a3104661558ac881c70fdc0c5822b01c61aea085c21f030a03b402a409f8cce027c0cf4105973a15cc2ec84c1020a109a083c54d0982109c22d843906e6008c56b4105887203b40bf40f18b661da2076c5b505e6038464840e5887205fa05dc2a5054623c205bc2a300d502c62ec857b0c09027613080f500b5023623584850b7216cc22c853b0095006667680188117002428540738af604e2025c4850c0500662f685eb145e0064518854d194a2132017c7690f0e19a42db85b3053a115c2a140198bda00644ef808d005e2b1402585ed0bd628bc0458229045e23fc2a981cd09c217e40318547098e0e34129404b8bda02340178c330552161c0398a2b0032277c2f58a2f0be20b1c34886190b1a1e0c2a88c82805f161c04685ed00e628ac00c89df0bd628bc3c98791011616942f88a33013a179437486ef0de219bc30c86930096149c27088ff045e2f9409f82c716321e0c1e583d7026e084c2a886350a8a18ac0df86c1005e07aa025c5a50bca1bc434985ed0032277c3c987910bde17c40588a2d115a08cc16382cd1576012c13681a1074e2aba058c587011a17b400c89df0bd628bc045813911fe08bc1228aba811b17b400c89df0bd628bc04585610af615b45168a31016e28cc05882b9011902de2f685eb016e28ba058c5ed0bd628bc2b68a310af628b42b0801913be022c07280b101760b2c42640e58bda17ac517808b0a7a3302058c073185e02c42fd85ed0bd628bc2b68a310af628b42b0801913be022c2d285ab01ca073447f8b710db21ad427b819b01761cec215827f011902ee2f680bb011503962f685eb145e15b4518857b145a158400c89df01160a6c05dc25d011902c62f685eb145e15b451885610b32027451940738bda17ac51780730ba628cc05880b78ac215b404e8a30816301cc2db85ed0bd628bc04580b10576073c14d40b1801217b42f58a2f011601cc2d984e111fe00644ef85d3146617744a385d9145a12643c987910f2a16942f880bb016e182424580a70152039411780b1013a179410982ad0aca1bc431986930cb2056416640e58bda17ac5178a310a9a19c442640b7801202ec2f685eb145e022c03985b309c223fc00c89df0ba628cc3ca85a50be20aa415e80b1014e28c41f8854d016e167a05dc5ed0bd628bc04580730b66138447f801913be174c51980930912182415480b11462090c12340b18b4a17c45fc40738bda17ac517808b016201cc2448c9081630aec044c57f0c0901ce2f68073146202c451980890bda17ac517857b145a15845f585ed0032277c046c947115a16ac11981070989022600485ed00e628c40588a330f2a18a45628c330916029c05485ed01160ae44a382a9144200644ef808d0bda00644ef87930f2217ac2d685a50be20b1c34786910cfa186413a82730b1616340768211075602244568689034215a2039c0090bda02c4519801913be17ac5178795011616b42d285f10ada15343b4851d115a0aa415c82bd145a251c05381a100e609cc1148c92816300242f6801913be17ac5178795011616942f880b1146215b42a6876905520af40538073016f08a430b40b1801217b400c89df0bd628bc3ca808b0b4a17c42f286f10d2602742b086030c0a054c15480a7058e08a411788ff0aa6073403184e10a8e01e404fc4c704a502762d285ed0032277c33b808d846622b200cc009011617ac2d285ed05622d440468019090a122c2448a2f013a28cc04f86050ed215842bf8a31014e19dc0b7841e813f00240468019090a02742f685eb145e1224245808b05622d442db85dd0bb21aa44a38a2d039e06bc053816f05b608ec456852d03422aba00cc5ed003202745198a2b013e176c21e8a20813f00242f68019013a28cc2f58a2f011a022c1588b510b4a18143b48561078e15fc518867704520b6c60e89e102d2029a00cc08d0116123c04f828900120ac45a8801909e62d1c2db8d27039e1aa204fc08d091a17ac51c809f013b00240db808a813715340dc408d81160ac4304859916ba17ac046809b013a15b451c809f944e291a04ec6151311026e2cc85ed1456288421e8a32811b022c15887bb0c1210843a785eb0bda11cc2fc8539145e262430a8557067d022e2f785ed19da267a028c48d0869013e2bd872a809b2ea4098404b826e19dc1028213075602ec15740498bda2ffa00ac01504d1011613485bd086d010613485bd082d00c667c81148013002414480448057095c35440178b7a0a1a00ac5bd0835004e15382ab03be2f8a004c04505060114018800900260a343d04013806200243aa808b013a02342f185cb002e004c5c980e5008200240098b93013a02340728031002e1d542e585e50dd21bbc3598663002a1e64015822900621cb40468189042a2f6c69e879b07da1e72015c03100121d542e5808b00262e4c2f286f10d261ba4341809d011a03940244015832a13942dd8ce8802700c4004872d002e1d54045802b0e920a9c11580130b96022c027804d0bca2e0c5ab86f104e21902009c0310e5a) (ReplayFast.packedGroup 6 0x90e2f785eb11d5012e2dc848505ea012a11fc1bb179a15f41b9423d821a1224057423b8bde17ac4cc423185522c8a10ac55d14e508461878b14841f0d840a380fc83f31ecc0ff41f3897a00a20f5c2a70ffd077e47a82a51329071e47b82a5132d06de504843d13f1042e2f7810a830b06142a341a582b216fa019cc2b022a00ca0cdc3dd07de029a0b6c2a711c9059e029800482bb11e40ac8317083900e601c80fc827716e420b41278aae2b2a091c487015d0436026816d038d042e2f589ca81bb10340f540bb836e213203fc65f03490126024807f01b9027e09d8cb4800b175c002408d8ada153404f876880631ce40b38b9c805f125c37f40078ada153401740058002023400387a3000a00640188858803311cc14385b50031023604680071486001451d85c310b2269423d89350a0a33e4482894f021a17e4523824f0aae0a442348a1e811b001c10a8858806324d40184019809a0232003c007021602ec00281230062047c61a828300321fd43f0880d121a353442a846319f1048e33f8257000a24d439a8ce50a0a06240c68159159a203442985cb0bb21f4c5fb410b8176001c002810b10a200c623d80308217001449a88508177001c0028473159e33b4097804d08e6095c67c8ce5042630aa046c25f03bd013624586fc800f049c0468005024602ec026846319ae042c427815d109611942e4884d080a001c20d8aed10a9042e231810b000901362e0800500321b8c34d86c70dd229a402688230fea213c429843d0ae6212c30e8aa9109a2124082853510a9042e08585f88247001400c8acf126a118c0918d4d0a0a2032093c08d10a228d461d820e811b00142398acf0ace049c10a884b0fea0a1c3f085c90b6a1c5c0468854824f00142398acf025e2142085c557009102362b6854d011a049c3b48603013f042c04f40058002001441a85d70335071e2b780a68337001442b81c7186a14bc67281890506001442c8851101a1f842e58233159a2fdc3b3867710a612c40cd85610bb2143a0e3c5d7000a21640f980050246071c0fc420b88da0baa0fcc84f03f2082c231846505d62132105c5c30032352c6a686130b4e2034357826509a107e6427843d1095071e00281f319da159c00c8859109621342e48d4b0bca119c37488490d66071a0f9c00510a1071e2398c19083a1fd43f082f90e4106de233884882cf054c59882be82bb213c23488488273106c00a8409080e064c0c680248247143409c898e821b26944f382ab129d00f62ec857b0c150016002804d02ba1db4158847b024600f41b48c030bc212bc086848907ce06da01ec005009a05743b6847b0bf211ec20e8131007a341a0aecced02b9048e23d85f9024633b4098815d88f6059c0ae8cd7082e16d410541258926029a091c2b103f207cc3b68125053d037623d8ced082e10240ad404d809a0122032cb5b0246122c303404d987211ec2fc84050812056c1cd8b14809311ec6768417083a1024203831d01ba00f40264005800a30fc11d812f187614dc11d8005025e08f43368115046230ec00c82110b86071c51d8905145228cc15384650802120430980490d5e0d8c50d8a4500ca339211ec47b169630e458a85b50b7a102427681cb04d1071e67281890a0a30ec23d833d0d963472097c47b02ca04c425786ed1629044623d807f025e04445a5875319ca06340e3423b800a11ec5a5875319ca30e40c6815884630db42ea422783121b2c26a417588f6010458a8287007e1c1a08cc5c302310016002828d0bd100166a7800481bb2dcc18e400581ba085423d8c390b6a16e42de840508060014134812b025e0cd461e81890a0a055460e89bd02b22c541e383c3031a05d417c86dd0a8a145c11384d50d761a4c11889e7149204fc4824227934228fc52089e312961a9c480421b8382076a06ec47b01ba16d420b40dd88f6085410d8cd70c1615842978c390b7216f42028409080e09a40ad8189137a00ec012818d02ea2c4458a82f912b20c7464a822709aa1aec33a8231134a279c06e890509e2291a118cacd146e10f45124227948629044f18901147a171c11786768423084452140bb8176263c15388e08437141423d814b057e089c30185b51871085e2dc85bd0f79052e0a58b52815f02bc301421588f630e40b284a9000a04aa109c11d0eea3392077c59301dd084651a820f887a288a105c2b1164a2e2430240c785e20cea004c009018d02e600480b881f3002407c40af801202ba061c0090185080e00487f0840300243d341f780121e5a0f6c0090f51068e00481a283d7002426141e580121e3a0f0c009161d077e004859081df002407741cb80120ba20e3c009060906e6004864e836f002417041b5801212820d9c0090aed06be0048b368357002453c41a980122c020cec009156d060e0048af682ff0024506417980122bf20b9c009047d05c60048c7c82df002460340a78012029a0b6c00917d90096004802482b300245f3414d8ada07340a641578d921afa0a4c0090291053604f86028293121c64b8629057a15dc1f884ac828b002412b85db0b26121c64b825f057a0f7c2568afc8287131c5bc411f867220d2003c0090aae15b4326836d0eee001c0a1845d038e08fc1f4811e8287155c2b6836d0eee1df40c285b3027b087c3b4413b9842145a09cc2a31069))))) (q (q (q (ReplayFast.packedGroup 6 0x16e0f6802700b60516676863880b711ec6a7813905f2172c02d85e50dd21acc3408027028a2a4c19a894d0546095c4e3414588f604e40138b1701cf30e4073828d0b6a10241e1405b9876009c4fd843d1416089401389fb087a282c090802713f610f40ba8a0a804f016c5548026823f121c0a2809502be0fac08f41458bb6121c0a286fe823f176c38f86a5192e121c0a48701029e0dd414040bb88ce20ea02dc05b0ace009a02dc0270bd602ec02d82550b961f0408f82a70bca1ff437484410d660ce46728ce1031234f40f5411f907a110408f84030832338417c8add053905b614782a302d902ee01380bb0bd6095666b84631a9902ee02d80270b9617943748695080607b466b8ced19be17dc17c8add10ee2174125872310de110412b875319ca0d9c428818d0da20c0444180250ee60d5202dcc3b004d00ce15587810385009e013805b00ea00cc05d8026844b059468240bb80b617ac2e5830b07f20be456e80bb007207ac6a68ced079102ee14384090b7a16d41fc830b01d200140c681cb087e1ec202dc25d0b960c2c1fc8aed0781009e0198255004e0a141128ced050e0e3c203840900b60a9c19c843f0ff1016e2e585e50d0217ac2e08d4d017610fc1cd4027844a172c01985e50dd21a8c2f58ced0082016c01383cb061e0ad46a5428582ca11dc343834d025509560f682258b9600cc11285eb01d209540c48d1e844b172c2f286e9044a19ac25a8bf70312170414283b0844b172c1128add05f22c52112c5cb044a0f0201ac03501f902e625c80b88777156c13485bb04b6096427483070632009201cc47302ca242401c4255850e16f42da8473083a33b40ba82550e460eec06682ea877707ac6a5417588e6353c0b28175026204ac066834d806a242a12ec3db074611e418a8191032e0022118c159082d07de695834c80b707b415387c10e1a1fe43fe825719ca30ac0818d0d18de1fec236805b03ed04461188cc080930c2c0888048844b353c2f286e90d6617ac6768b151872039c17c8301007e102456e8225004a0eec12e40278b96179434085eb0b82009c6a6846910d90f2e1e58441087e292a1e5ca19087a28721e4c2550616001421f886687830f04535844114450f0621f800487570be41b24033875600cc1e08473050e26a420487610e2a05bc0c143c78bb2011c2df43c180660eac239841d0b960f021e1c18d03950f0617c8add107d0eee0c68182876717ac25a84cf082a18421d4c5eb096a16ba019c03313b907de4d4816e83db07dc6a1819503da33a44d4831b035100ce1d483ab0bd6172c1878ced071a337420c865715f217dc2dc85bd0812352c274816f0f82025401943a98b96179437486a30d661704676830b075234f43d283b1896a17ac35986610d720ffc02e43ab875611dc0b2812b1a1a0ec401cc47702ca2c545a480388763059423b81311a5e03f406688bb0069033606682c1031a03a21d7c47702ca33740958b151a1a0c6c5a48b9a851f0a3c47943ab8b9627746a28b1505f233b435986a30d722f2c10883a993da281c4fb89f514010e6e38d886502de009c1ed885a871b065418781ec870722441bfc013114d0dee5918923058d0dc644888cb114e08bc629436d832209a2184c30903510da623e872686c731340be8cc086ab30c439d435184760bf46a5425d84ba352a091c4770245049624a81248687203c0138812867f0a8c40442d1854e1fba130c97d0d72260a0f6c3af03da1d042dd87348403350c2ae8bad09d60c6c10041f38b7a0b42079c26101e506d625c81f28247176c09140eb8b8e03aa0cec5a50ebd01160ce8044808f16dc02340459a9e0112020cd4f0081007600e81b4856711bc159433b880e1cfa19ac5c30f590c5e2e785e68483028412043058b8616c2101c4bf040507de6a181f683db350c0f642ff91ae259c1e78be4859f0b3c413419d9a9e067217ec2f511f20a944cc42f5854e0a8c47542f390860a9c401425184a220da178c2a3105d09461518824829f325c2438655029e0942112c6390d72293457f40478b7a011c11242e18bb20b82175c735178d0ba61608cfc85c3068c0d242df83122bbc26a42db8b7a1cfc16842d78de21a4c3778619045e13bc5b842d59a9a25d2168c61b03510b365f2849d027d0a6614c860482f30af415d8178858721c4233885e85830c4415cc159050d0ade2e086131a961abc2d385c90b96133c4b042b588c61072125c24b1059097608a817e84970a8c41f40b98bb202e2022c045086e065c12e41f583ea092a13ec36704f9077e12b81de85630c4420e42af829e181a156c5cb0b8e25f20efc17303de1c2a0e3c1c7054e0a8c474417f82fe077a14fc2bd090509962e38264853b07ac41f429590020a9c420405b84c2016a149c43d11c50a46498843d12590a3e1528992851b0c4418081a88227044c0b742838352099a140c153029e10ca13fc27f054e0a8c468427f92520a9446940ab81561f8a13dc80f08d22052139cad110f509c6193849684db17bc2f589d084cb17242e5896283fb119c2348a7e809711ac02541f983f207f2025c5b3009509760c88158808311ec4d48041082e10240b7411790c2119c4394047890a011c30340f3822e03ca12ac86f08ce2172087c065021e121437f4247881e05ba0bfc2a3054e239a0b4c16902fd) (ReplayFast.packedGroup 6 0x76411042478b66091a090c551192a04842a1418f97b2063a0a2c53f0a9e06bc080411184ce16ec2db85bd082e05142fb8111020109ae153884684c3005c133423584ae06a40ec823484ab170c39e4185865e18bc17680a50309091e2a6895d0a85090e69e8d03154108ee2f685ef138108d62dd82210351089e2f685ef137d08965528bbf153d08861b58c9484231acc681420d87a233ca005c00b106506b60d6800483fb240c0d088d481d303a446641f78e762de412340dd898203720f5c191097203762ef80dd0049070e1758cde835b06b41a48345163d06b6589834b179d000e1ce82ed0005063e5248a1f07a228ea0bac19702b21062088c11100da0b9c141415f9842349426e414f82fa06b40dd41458e221062099cc210a021372090c22103a5044e1e28d2505ca2baa088c03f04d5042e1068ad4821316ec17b40e991620d9c45e40c5896e158c18b40938f8a1622004cced00120f6a040c1fd149e119452c400987460c5423c855b13520e9401d8009031e020404980c506f20ff2065c7f708ce1fea05dc82508ce20a2013c0bb106d004e0138013103602e60138013019630ec009802712f210f44b240278172009c2f580130b8203a4084825d03da33b42b380cd071e042c34d86d71a961724132833d12a2007417f410b927610fc49c40cd901e119c40940b9804e004c05c84630be617046768567083a0be406688170d721abc1a1830b101a10fc40840cd8ace05d445d80388173009c239841d05f2159c2f5801301722fc4185803902160ada05cc473083a0be42b385eb056e159c0ba810b00ea19fc066405b8b8e352a013c02700262aa41858be0804f004c013805b08c609ec03f81f70221016e05c8027002617ac0898d4b0b5233b402d8ce119be0be4090894308822552090c8150bd6170437c869f0882126c4a34113842230ec5f040b9804e004c05c810983da042a05cc01303da02e2013c013004e33b403fc95312d501d619f880a804f004c08485eb004e352c2e385c10dbe1adc03f8ced0226335c66f85f705f2294403a82610eba1dcc4a541138b92004c408410980fe004c084810b85a2202a084c07f002604242018cdf05f2202c19f867f04ae339440b818d15ba017c2e2881905d6072c07a863a8213004c073c811087a205203fc07f0bd630ec58a82f9056d01fe009807f0173045413f407f802630ec5f08d4f08f6039c09c40758bd61ae44ba895712fe09f44b6405b8b82184c34085e50b922042013c5eb0b821b7c35b844105aa0bec4aa40138026009c03a80b8804f016c05c8013004e03a467682c280b7004c05c8075004e016c00980b9021201fc17985cb0bca1a042e08ced050e16d42cb861312220b5c5454109804e210c05c801300ea01fe05c805b00fd03a62b383ae8173004c01381090172097413940b980b6009c08482f3017235342f7882e8173009c074805b02120bcc6a685ed04ae004c33f85cb004e179437786630212016c67287710312064408587e910e22e8c05c8886821733b448840e981d20426013801300b6172c08a82fd0212042c2f286ef0de21864349811306d20dc41bd82ab11d6271c4eb8c69093a2f92089c463169618e4088c0451352044a085ca0b08d21bd44f7410980b6009c08a82fd0026172c08485e50dde1bc4331869302160da423e83710d1609141bd83bb055606240cb819111d62e8c1158d4b04da2acc39982630171042e2e585e50dde18646a681150bde1ccc12189c7135611c439380d713ad042602d8027022a0bf42e5814e81af0f445f24013804e004c440805b004e004c2e5815f0bca1bc434986e90d061acc06b810908c6200c20e82f909aa1c841bf4109804e016c0af801301ae0bcc11240d785e6172c2f286f10d261ba433788030fd22c8c115818b16f5004e00985cb02be179437886930dd21a0c02d802702ca11dc343812b020603fc06b891b1396339446289bd0221035e0af85cb0bca1ba4341801302ca11dc095810301fe1a1c037866f00b6009c0f5839700ff1654142401382be016c013810b11020bcc2e585e50de21a4c37386790dd21a0c09081450c4e110c417824f055603fc5f181c304ea04cc06b88030212004c5918653159a01fa0a2c2f30b96179437886930dd21a0c11a8d4b0486062c1c141218b96179437486b30242118c313840505be3392085c5cb02be179437886930dd21a0c02d8027022a0bd40a289cb0216246c15580ff1a2a040c0aa8d4b08c604aa0a2c05b004e05140af42258b96179437482351a9617bc121818b114d05160a2847d1696172c2f286e90d660cec0f9822704d107ae47581e3114d051608a82f5028a172c2f28d4d044a0eac399415f804e283c0af8aa9061627ec21f89e482bf009c4f7805b03d6057a112c6e90d021acc19a41eb804e27bc02d85cb19da159c1428a0301760bcc6a5415f8b96282c234812106a1053e11d8d4a8243045467282f3031206746a5405b83da016c2af8bef00b6009c554830b0e5e001202dc05b004e04840a740518816176c028412183da172c2f286e90d661c940668273024220bc17885ef1a9904860f688810e4a04820a7c05b01d3009c42140cd88e604e414380cd01d2101c0c9831c82431d4c6728257031a25340ac805c80b7301402d812100b6059423b8d3502ea016a0a4c5590ee5)) (q (ReplayFast.packedGroup 6 0x24c2aa825b0b7616dc3e380830e5220e40b7827b0212044c1de860283a7006c0a2811184c604420a2c0470036051400985bb03a6024e00987ed012606120a2c25b04b216ec2db85bd02520e4c29f8145062614b2023c01b04b6011c16a80130e5205bc0cfc4731351011e00d85bb008e004c0cf81d38e52155413d84e8833f067c00d40478b76153c023853e833f09642de819f00261ca4174827b0a5a139a0cfc4bf04f614fa08bc1171429061e503843d13ed0616009888c830323ec476891f076e23720bac28b10c5024e447888b096e158c08b88df1232024c4834117845a158c2c586d70db21b2435a87b917ea24da00dc01b04cd014e132811700a502ce05988ce81c7038c48c401b99da006a071c0e3153102860508806824f08ac0ed410d8bde2aec119822b11d9035e00989411426285c5fa8a1481a7230c45b843b115d02163f187eb0fce1f6c06b87de80370a2400d80d3010a02bc2ab810d0616004c002852b094a09f409388ab1282284c0a089fc824f201c050812681c72a5c0718a9482cf275449b89b702830c7c2b54127918610ec45b410d8aae15b4078852b07c6167c5b58b6d092e19a410c814081e315b404d859b16d62db40688d17056902be0118013108e02b640387ed014308ac0b340238a9a15b414e85b3033e150c0568669077e094c24b80230142074a042c2890036034c0078013108e201c3e087ed04561ca41438473008616d42dc841d0a5604f4057823d010a0b042bc81550c0a0aa4111818703120b1434686b30629003e326854d0ada003c23a83e5024e167c2958b6b07c2043464d80f11721003e2a6829d0b66003c0cf81e704d1034e12e80d282cf20cc40f821b1119034e069801b02ce0a2400987290e8a0604134819102e9060600982f910ea21fc431886b10b20e0444641678aaa0a242b6824709760e4c29f81bb09ba0e142b8859f05de074c5b68c11003e03dc07e40d38b2e006e14483350036034c07d412d8fda0c5c0c58806817708ec5028a11115623f44a08a1313fa266c20085c3017503ee4238b0304761f0444285c30bea060444587ed10660edc40f40d3866a14a414480428177062c0964043850e11cc2da8407083a013437f80db0912326424880fb028e1fcc0b3401b866a0a24132801b051e014c18587c104ca0a3c05d801300a607642a885e50dde1b0c2948245000a0614021881d110621a444484f90fd502ee57c8d4a808709942f286f10d261bbc30c8d4b0c7a02ec3f782cd045e010c5d740bb8556034c16340538f8202ec6a5401b8512004c19a8529003607642a88475050e0c2c2da83f9009a00140c286ff01b6124407d814700a5006e1448013066a0a1c23985b50b7203b420e804d04d21cc401f86ff03ce0664244854b00360bd219ac269066a097419e434392e2244c5d18a86867b0a240c48245067a0bcc3948847111e02cc0cb819102b20ce41a1830f08310d0e1f9818f067d02ce46688c9112622a40598636867f08cc5d8433d8512004c179c54f09760bcc101833912de2eb4103864b047d0ce626f8418866b09a40cb819105120b54009872905710b562a78cfe851721d4446828b10d50b0e2b184b701250ade11d8a6f1506100415b428195ca0a0457142b792f62a5c4e48a950b9e093c38e42478ada064425d81bb048e0b5415b4247848e0b0c0cf85711a4109d654f891d038228444e782751301048e04a81228667170c4a089fd140a28542e8840107510cbe2ec8b870446143a17fc2a50899089630982250d5e090c4e78a9b123a0bfc54e43219512270448a8a8d05ff08bc31b42fb94220bec34282fe860b0604182431d8476170c36f86b71562222a18dc30914210b461688846862f08ec36f86b7062b222c681888485af156c2dd81a9063213a209ec2d7027a04062b681010ed104b6127812c8613273c155898085ff2a7454f8a9b03822d5217eca11153a273c4c086c5123907060e08a9c85f7260454e89cf0a2a247217bc5ed0bde264217ac57f02190bce2a485430afe3482178c40f06a9004613986e5002202d2176c9371302237c4b9853513150b9e1908b1d09662a82172c5b3033d0b7e2f785eb13b10b5e5fd8c4f0c090b4615188328113074c6168088827f03b42a540118bea1b94349813f11de0aac46f400f802216cc168800f08a215140568608801f0044007857f0afa074c1b98548815b30b410f82bf004602b216ac36f0afa150a080cc850c05028e13d8b4c808f16f42db810105ce011c1b9835b01461bfa168c5fb04a6150a123c54d0ada091c14e859f0b662e340cf42c38ada0f941ec82b7033e16cc3b485210c050ade6908c2d01420ad624b8668848f0a741da8246855f05fc68181c6854b15ec2ec804f04461812147c5ef0bda20a2028c48d0bb6014415786fe817702ec57041178bda17bc4d8843d1371032e6a58d4d0b8e24ca05dc0cb022e02ec14780cc811b15b42ed845f01190a762b6808d811a180a14ac24f09662caa147c2ab17f109ae1358806850702840ea870a85032b3404042118bca352c374829d04220a5213fca150546276213ac22f03b509ce13a827284fb3494199859a84f70c6c18441c1939e070448e426d84da26ba13ac2a5054e266a139c8ef054623f2136c9f112b6241c28a8a62821316f40844221942e0a8c4ed41d9898e) (q (ReplayFast.packedGroup 6 0x145c19481bb09ba00be017803d043e0afc0478249008e100c02a4047832a1d041c58214807b0cac2bd84550982176c01e84290e7607840cb82d6805f0cac2bd826e804f009c44780091552009c4238027010200240178047032a0e342968200808f08cc2b3805115ca0b4443f823b110a218c1e8893e805f1fb4013c0091552009c00488450ace01840178d4d00b62612017c20b044d009e0048aa9004e013c023801301020024017852915c2004c2a985db0806082c0eb82f700960944125883d00ea0f442e58205108208a456681890ef606c2025c5c10c261a043558a691279009e0048aa9004d00be0178080804f013c11980470026170404080090bb6100c10581d7005e009c294808900ea012c2f784f504ee1832025c04b125d022611985cb040a02246a6825105460f4441540898bda17bc55781a11375013e3ef80091552011c05580890b820024105804f0bde353430989ff1131022615187dc81030204009888f0102004c3f680891426045c47e40898102004c0564081808e0204004820b011203ea040c0470f8200242e080810fd6027c3e882270126184c40e8af90b96179437386f10cf21a4c0c08b23055620c204fc047010217043e080610126184c2f7883081271a0453488888103002402880930f820024147808108c6335a040c089013d009e04080cd0c7a03ac013409f8b82184c34086ab1a96169c2e382ad04aa062c46c4093801201440238093012a02aa049c093012b2aa400440938f82011c3ed804f0bde1f7c2e0869b0dae2f946a6889707a22252044c403097612fc051873b022214fa027c63d113e012e2f680ca808f159c004400b8ab2024411c821f03f207fc1ca859e801333b4023804f008e0024005804d009607b444285c304762c0c37186a1128a218c43a887f10d61204145404b808e012c027c00105a1012e005804703da2214419800b17e200240258083009d012e202804b078d020e43a846710c5013e40f80090016013c12780830ba221aa041c2df0b86184c35786e308e60ecc44640538b86285450284b517fa10044fe40338af600cc0a78702809f2fc42ec84c10aa615ec0278a1b198e2e1c07080e4808f002c0048047009b176426085530af6286c2a2817d089a027c28b834f06ca0c2c21c40438376137428d817d06ed00ce099852e801700040058009173a1ce40a982bf014a00cc6768496806700240058739173a054c15f80a5044615cc2ec847302760a1c287851f042d002e0008ced009a00cc02182df0016002458187ed00a622142e186e318c6223c0418005061621fc423826d04660832041c2df0016170c36f86630d6e201c116818b0e420d1c67940538fda091416f800b04ba211c447823300a633742fb842c80a72c0c1f9818f14b5013600080090bb200cc23987c300861fb4029804d01b60a1c20e86ff0b7212440b58083170e0cbc111852f069e145a041c5610b06029c3ec87d50ea21e3406f87cc80a700242ec87c30972014c3958b87065e088c28d8517033e0cb2029c00908e61f0c0218583009a107406d849102d61ca40534043808e00ce00080090bb200cc09e83ec8067002400dc57b0bb21304152851705fe006c2978323069e0c9c1b28391011205dc12c82688037153c26e8137085a308200bc39f02ae2fd2004c001001200cc567846d08c6156467f8053002e006c16f81ed05a2061444285c3012612d41268043012a25a43a389728087275449b89b71382100417140338036014c0048043000200ca034ca9d153e2a5454d89810586297a019c1ed002e1fb440f806905a20b7c419803319da2c0a019c5c30d36184c33d868d0d7e1abc06b8033048501a603489ce8087000400481ed0a5200240f6804304c101b60d0888a80d32a7454f8a9b13020c6c06240538036011e0008012805f350c0ca853f072614b418983030305006e0008ced00a6093400481ed0aa633fc00d8b03047600bc4428095103d00be1688017047627544e089b7139e100438e401b80a616f4004855319fe006c017804700d22f8421e8759051a1062034c0690bde09942e085e5087a1ba4167808308ca1a6a034c291087a01b2017c02f00d22052017c265005e225a029c0090aa61f1c00481ed0aa633fc02988850002024e11d8b030126207c11d824f012b21d43f6884710d6222c2008305076d024e16889d5096609a40c4825480a7002400d80010aa633fc073826500a601a421e82cf00da17bc04184651a95020e53380eb13e501b6167863d136226d42f68ac280d320ac41e80eb10f1014e0178047887a1f92017c5c11172228445988c114d217b42008294803700240f6855319fe000400d8047005e25d2023c047087a27dc4d980eb14e1011e5038a9101d6270a017c43d12c1006e45a843d117d005e00b89690b9a261a00bc5cf0ba229da004c001003600240178047002e16f4029846f056631540f94053802622142e187c1160604b2023c02f003609642dd81d9024201b40f9402f803616dc017804700a6226c12d85bd08da10c408d4053808e005c0574047802e024c017cced002e006c094800900a603ea00bc01700350026000801b008e00bc0cb8009097e08d2017c55b04b609642dd85b70b7a13942748319060e0c340d781a9184a14b40348095074232e401740478036011c0a281d30026) (ReplayFast.packedGroup 6 0x95c0bb8015185607541418213012202942bc85550e8a0fd200ac0010cfe0064672854d0ada001c04d81cf0b3e0af400a4031802e1fb2013c55519ea167c26c8a56802f000400880170025008e06c80fc802f15b42a6867f003203c400382bd0576005c2cf8b6b092e180c22885b5040e106200bcce50cfe00560cd852b04060ce2008c2450002095c67281890732005401380170026020c5a287ed002203541358023037e0a6c1548ab9181100460098a130022285a013c015000233941cc8189048a19fc01380830fda00bc0df8022805f095c150870b0425009e0c4824504ca009c14082110bda2aec0ce890f07f62802013c473050e16d420e8241047a1cc200bc2d5002a153c25d84e30002095c101830f175a16fc0af823f0b8a06fc67283990312091400b80830046034a00bc3f3048a179437486ef0cde198c30c808513ba009c03085e50dde198c374866f07e6091400b802784661d9c360833f175e06f41a081fc8047211c0118927131a2a8c11581a11705008e135823315762e0c55c8bf300da237a00bc805068617b46a54015800219fc12b85290ee233940c884d9034a14a40008ce50b6a0ce2008ca151282005c4f88a1506ce2812007c17b099500262bf857d014d000e12c836c800333b40008003186e058c671800904b202f468286f50331002e0fb8268801330dc0b1828919c6096c16e82d9017e00ec0fa40038002000c49a80230002000c00585d9001230ec018400b8002000c5e8800f0172004452e82730046002c5098a05133627c450888fd142a0d9c013400b94ba09cc017800b0b86273c4c081c1024e2472005c2730e660bf434d86130dbe1b8c33d86af0d9a318c005826d05da00e428a8014807327541fb88ee805f297446488a9118e224c07488cd004f170c31040118002000c5e8811f0509003e011800100062f4408280110252003a011c001000611ec393401592420edc46f4011811a008a001c001004e004402480110002000c2ec802708fa2d2c5548bcb06760b6c29782690eea056c03e8c7703462c42008c011002a000400185d9004e002452e8c3b1a9e11ec026813905f2006c01c802f13362504508824f066500e611d89db131a2a3c1108a9f154a29ec12785c3096a2f12017ca5d047600e401785c3152a2a1452f8a750a322a7201cc2a304fe26bc4e489c10a3226da017c233005e0c6c604402f94a233cc53183d11531006e46788b1118622f445b85191199004600a82730002000c2ec80270012297411d8c3b0022266c4a08a1113fa093c00d85d100a50046000847b1876005413980030bb2009c0048a5d047600bc00d82750b861b7c37180110ce61b34631815504da04c409582ed00de040c0f180ff11dd00be01e88ce801311dc0b286870256043c12d826903f61dd2001c0150002002402280410a5211f45a5823b15522f2c19d82db0092000c01c8005066209a413982fb03120e642e1802f044a02cc190816708ca038a022c25d0013005400080270012010650885c31282266c1278a130b9e12cc502878d047630ec23d89fd0176100409c82f90b5d00260138015000200240208a5d0a5208ec61d8d4f08f604e417c804504422a8c0358a9e808b297411d80450466012c02382a3135e27544e489cf07a20df4558404794ba08ec02382b68097170c55c898115360e9c0d08aac808f3024679830907a21ab45304045919222a405b88c6808309cc1228a5d0a5208ec61d82b7005e00f41198ab919e6127c008403d913a22a4463811911250026000847702ca34bc004813102560a1403d81fb030609a401085b700c9002e00589d8805f276c4c688cf016a2a8c4938b231882236a013c04100010056000801318060052001c47d169615445e582db00920014134877500ee056c370807d137a022c64a83870716000a00ac013000200542ec84c10af60a9428b84391aae02c450d821f057e17dc0a54015804e00040178c3b1a9e11ec132803d05ee27a42f286e90d66352c00a813905f2061c02f81b6802b05fc0e382af00be062417c8014807b14a461d826508f6004c2f286e90de21a0c349803d0be6269c03f82ab01fe2c24164403d88f6353c61d803d027201142f7861e808b0be42f286e90d6627340228233040a19dc2b08071008e04d418881aa808f271455889c2808b228c02f88a4807b179437485c1048a00f434d85ed0bde043444f403d82da0a8c1538292805f0004009804503da0bca013c013000219c437b80090aa60a12005c98b076e2a82004cc9702461952000c0090002009c028800a804f164c22280ef0512023c0b4400b8002002408f800b0e722e7424a82bf012e024410c85730b262aa466b85f70ee60fd2005c00b00261ca40048cdf05f2335c000811f0016004c013888500262c0c168831c804f079426d80a28017000400485db02021e1c005821f07d9002e00080090bb6153408087870ada002c10c821f0376026c2cf83e30a55002e2ed829d02021e1c2b6800b159d000600080950012009c01e802f0ace011c02585c31109012e16882df08062b94309888d110a1abc02e86b8808f13042bd82a5065100be01e8847008e00f401780270972002405081950e82350c0514047807a1fb2017c027097200242ed857b054a06ec26e802f0a2d00f601380090bb6004c260857b054a)))) (q (q (ReplayFast.packedGroup 5 0x9a43ba80f700120452009c4c10af6113427e86fa80131dd412b82cb0cfe11ec00981e70116002401a813080130584004813f1871004e01f8b148023003c0088c05025d0046000800f08ee095c134801103f611dc0b2813080230a140074003800219fc007825700062ddc0d5400f801e00440008ce50326063433f8479046100460008ce5001e19fc12e802f02ee079c0ae861a801f000400780110bb2095c33f8ce519d206340c9801302920564175841880270004007801100e6004c6728363002a33940c9818d0cfe056420c8ce5031a064c33f815904ae0b8407982b919d201cc2ec82f905d6006c19b84170bee090400c85810a12125c05387bb015201641af801d01a216140ff401d99ca07740f881ef052e1b6c1dc802d00ce211c4e9852315d1006628882710e550056000800f002201cc009825719d201cc6728193031a176433f82b902b216fc27d841909620be4395847f111a005426786b10d4205d200aca5f14ea2a7c54284471529004600785d900023394008801d173a1ce42b9825f005e041c614401180020d8c008802f02ee079c00a844d003214ba00ac257002a27aa00cc5d90af6069c21c82b10bee286a008c00106c6176412b84b9032216fc008857b089a010c019401193d60a0c5f4400f800200443a9867f19ca0634013801902b2003c20c8ce5031a1d4c33f81590ab2095c674802316be0c040ef80250b3a168407983ef0365008e01882570cfe0874175802303be2bcc13c40238ab216742d085fd16fe1b4a007c00119ca06343a9867f02b200c412b8ce9186a14ac20c830105f20d5c1a98025001e03cc01c82d3004609e201cc0010062004c2ac859f0ac217f466081bf111a1a5c4424019800200640134031839a0b940a640278002095c0088ce919ca06340c487530cfe0ae40ac802700ba004c00d806905ce1ac444686bd111e207c5fa888a804f19fc672818d0ea60ae412b8ce9039a334c2a9809901b20aec01386cf019203f2013c1ff002f08dc04380fc8023005c00840198cfe0062008c011108d005614182128023005c13580830062000412b801504522db400882a1053600bc081811d0552008411f8b450072302434685a310ea218c5be888c8023000433f8011003200545b68b6b092e33940bb8b390a9a15b40788451041203b420c40158002004400b826b006233941cc8257002a0a8414d870b005e040c5f4811d05521d140138021066208fc1da803b10b221ac40f8141111500ee0c4858f168a020c01c868d0cde1a8c34d85a3007608ac55e8ab503d214c4446403b924a2454225890680732c8c4034015800219fc008801919ca) (ReplayFast.packedGroup 4 0xa6c15d870b0542000c2ed867f005e03645f48ce50ee2002c0f584d909b6001c004c11d004203642ed8011005201640924007836a083c21a40058006176c000800504be001c65e8ce4800f00040018005053e19fc2ed825f0b26029c61a817d001e095c0e880070ada153407c860319ca00743ba81990396015c00484c1002610a437d40098bb615b4301854d001214ac169817101fa10bc1ac40058006176c0008257002a0a5c002840b091a11842df85410759001600080150036005400c860102fa000c00082570cfe007400284c10651001600082570006050c0e8867f002a0aec00c81250d3a003c2ed8ce5003a1dd40cc81cb00ae0014294836106ba051c0a880fc800b14b4002401d8976002a00cc0150002006400dcc2919c900660be80030002095c33f81d1003213042bd80dd0ee20ca200cc00104ae000c0a181d1002a176c33f801b0b72103c0dc877119ca14a40e58037000a0d841ae8325038a05e406780fc800b001400c810a8037000412b80030bb6005427f86028033327c0d6401580020e2400185db0532000c2ed860680232fa406c8434801f159c001c0010d3a33b400140098ada026c2cf819b0a55000e007800104ae09a4001818d0ea619fc0d5400380020044007800318060452001c0110002095c00782cb0006)) (q (ReplayFast.packedGroup 2 0x1c2c150811d001a007c67480d90cfe002417880c3000d0026000800b0056095c15080050e16000c2ed8be90b7e0a6c15d80d9001e19fc0398009086a03f409286cf0182018a005c001000a07240e680030bb6095c33f8ce519d2337c0e5840f01ea0bc431d800799d22aa40e1400599da000434e8257000a) (q (ReplayFast.packedGroup 1 0x2740638024800f0014001800104ae19fc00582a105361c2c06c82bb023a003400385930ab205cc05381ff00f2005a003c00104ae000c2ed80050016) (ReplayFast.packedGroup 0 0x5d70a0a000c61d800300020014003875319ca06342ed82570cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18882 : (runProg 6 (evenMask 217) (s18882,get4 s18882 0) p18882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h84 h90 h94 h106 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u106 (R u90 (R u76 Z482 76) 90) 106)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s18882 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4932 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1127 u94 94),Z5626,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2095 57),(R u127 Z3257 127)⟩,⟨⟨Z294,(R Z5043 u14 14),Z294,Z294⟩,⟨(R u90 Z1421 90),Z5819,(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2402,Z3589⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z5252,(R (R u76 (R Z598 u74 74) 76) u108 108),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,⟨(R u106 Z1740 106),(R Z6829 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2645,Z3878⟩,⟨⟨(R u65 Z853 65),Z5497,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u54 54),Z7581,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u127 Z2868 127),Z4416⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4966 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5672,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 Z2196 44),Z3352⟩,⟨⟨(R u71 Z330 71),(R Z5108 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5864,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2482,Z3733⟩,⟨⟨Z650,Z5305,Z650,Z650⟩,⟨Z1788,(R Z6881 u52 52),Z1788,Z1788⟩,Z2700,(R Z4096 u14 14)⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨Z1974,(R (R Z7650 u28 28) u52 52),Z1974,Z1974⟩,(R Z2930 u128 128),Z4506⟩⟩,⟨⟨⟨Z88,(R Z4986 u14 14),Z88,Z88⟩,⟨Z1228,Z5695,Z1228,Z1228⟩,(R u44 Z2259 44),Z3413⟩,⟨⟨(R u71 Z362 71),(R Z5173 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,(R Z6551 u28 28),Z1606,Z1606⟩,(R u121 Z2544 121),Z3787⟩,⟨⟨(R u7 Z723 7),Z5441,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,(R (R Z7130 u28 28) u74 74),Z1825,Z1825⟩,Z2764,(R Z4180 u84 84)⟩,⟨⟨Z1032,Z5564,Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R Z7761 u28 28) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62),Z4658⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5009 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),Z5745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2347 u125 125),Z3505⟩,⟨⟨(R Z436 u74 74),Z5223,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u1 Z1663 1),Z6756,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2605,Z3835⟩,⟨⟨(R u76 Z795 76),Z5475,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1870 u108 108),(R Z7310 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2825,Z4353⟩,⟨⟨Z1079,Z5591,Z1079,Z1079⟩,Z2067,(R u121 Z3059 121),(R (R Z4909 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4952 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),Z5633,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 (R u106 Z2119 106) 121),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5048 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5830,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u127 Z2435 127),Z3613⟩,⟨⟨(R Z621 u14 14),Z5279,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u106 Z1746 106),(R Z6841 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2651,Z3927⟩,⟨⟨Z864,Z5503,Z864,Z864⟩,⟨Z1956,(R Z7591 u28 28),Z1956,Z1956⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4446⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4971 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,Z2226,Z3372⟩,⟨⟨Z334,(R Z5113 u84 84),Z334,Z334⟩,⟨Z1553,(R Z6255 u28 28),Z1553,Z1553⟩,(R (R Z2503 u108 108) u128 128),Z3741⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5418,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1799,(R Z6969 u52 52),Z1799,Z1799⟩,(R Z2714 u84 84),(R Z4116 u14 14)⟩,⟨⟨(R Z966 u84 84),Z5535,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z7705,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57),Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4991 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1233 u84 84),Z5705,(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2318,Z3422⟩,⟨⟨(R u71 Z366 71),(R Z5185 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6730,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u121 Z2551 121),Z3803⟩,⟨⟨(R u71 Z742 71),Z5447,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1833 44),(R (R Z7156 u52 52) u74 74),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2770 u125 125),Z4206⟩,⟨⟨Z1054,Z5570,Z1054,Z1054⟩,⟨Z2030,Z7798,Z2030,Z2030⟩,(R u57 Z3021 57),Z4682⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5026 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5792,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,(R u62 Z2362 62),Z3522⟩,⟨⟨(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42),Z5230,(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42),(R (R (R (R Z466 u12 12) u14 14) u26 26) u42 42)⟩,⟨(R u65 Z1694 65),Z6768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2611 u122 122),Z3859⟩,⟨⟨(R u76 Z801 76),Z5479,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1902,(R Z7448 u28 28),Z1902,Z1902⟩,(R Z2851 u63 63),Z4360⟩,⟨⟨(R Z1098 u54 54),Z5600,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2072,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4917 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4957 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z5641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2126 121),Z3321⟩,⟨⟨(R u71 Z321 71),(R Z5069 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1469,Z5838,Z1469,Z1469⟩,(R u127 Z2443 127),Z3617⟩,⟨⟨Z631,Z5288,Z631,Z631⟩,⟨(R u106 Z1753 106),Z6856,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2662,(R Z4064 u14 14)⟩,⟨⟨(R u90 Z899 90),Z5513,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1962,Z7605,Z1962,Z1962⟩,Z2911,Z4481⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4976 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1199,Z5684,Z1199,Z1199⟩,(R Z2236 u108 108),Z3378⟩,⟨⟨(R u7 Z338 7),(R Z5146 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u127 Z1583 127),(R Z6455 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,Z2507,Z3775⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5424,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1815,(R (R Z6999 u28 28) u52 52),Z1815,Z1815⟩,Z2735,(R Z4154 u84 84)⟩,⟨⟨Z971,Z5551,Z971,Z971⟩,⟨(R u7 Z1995 7),(R Z7725 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2948 57),Z4600⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4996 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1250 57),Z5728,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2330,Z3441⟩,⟨⟨(R u71 Z370 71),Z5208,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1640,(R Z6740 u74 74),Z1640,Z1640⟩,(R (R Z2582 u52 52) u54 54),Z3824⟩,⟨⟨(R u71 Z749 71),Z5455,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1848,Z7220,Z1848,Z1848⟩,(R u126 Z2806 126),Z4248⟩,⟨⟨Z1067,Z5577,Z1067,Z1067⟩,⟨Z2044,Z7818,Z2044,Z2044⟩,(R u57 Z3034 57),Z4700⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5032 u14 14),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1358,Z5802,Z1358,Z1358⟩,(R u126 Z2384 126),Z3530⟩,⟨⟨(R Z515 u12 12),Z5235,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1701 65),(R Z6796 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2630,Z3864⟩,⟨⟨Z808,Z5485,Z808,Z808⟩,⟨Z1911,(R Z7512 u28 28),Z1911,Z1911⟩,Z2855,Z4380⟩,⟨⟨Z1108,Z5606,Z1108,Z1108⟩,Z2076,(R u62 Z3183 62),(R Z4923 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4961 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),Z5654,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),Z3335⟩,⟨⟨(R u71 Z326 71),(R Z5097 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,Z5848,Z1490,Z1490⟩,Z2454,Z3642⟩,⟨⟨Z644,Z5296,Z644,Z644⟩,⟨Z1757,Z6866,Z1757,Z1757⟩,Z2693,(R Z4086 u14 14)⟩,⟨⟨(R Z913 u84 84),Z5517,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,(R Z7632 u52 52),Z1968,Z1968⟩,Z2923,Z4490⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4982 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1212,Z5689,Z1212,Z1212⟩,(R Z2240 u108 108),Z3386⟩,⟨⟨(R u7 Z342 7),(R Z5165 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1592 127),(R Z6525 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R u7 Z714 7),Z5431,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z7100 u74 74),Z1819,Z1819⟩,Z2749,(R Z4168 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5559,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z7743 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121),Z4622⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5000 u14 14),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5733,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2342 u125 125),Z3469⟩,⟨⟨(R u65 Z424 65),Z5217,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6746 u52 52) u74 74),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2590,Z3828⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5460,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1866 u108 108),(R Z7252 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2813 126),Z4336⟩,⟨⟨Z1074,Z5582,Z1074,Z1074⟩,Z2059,(R u127 (R u121 Z3055 121) 127),Z4724⟩⟩,⟨⟨⟨Z289,(R Z5037 u14 14),Z289,Z289⟩,⟨Z1388,Z5812,Z1388,Z1388⟩,(R u126 (R u106 Z2391 106) 126),Z3572⟩,⟨⟨(R u76 Z577 76),Z5243,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,(R Z2637 u52 52),Z3874⟩,⟨⟨(R u65 Z845 65),Z5490,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,(R Z7530 u28 28),Z1923,Z1923⟩,(R u127 Z2860 127),Z4400⟩,⟨⟨Z1118,Z5620,Z1118,Z1118⟩,Z2080,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4928 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4933 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u94 94),Z5628,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 (R u106 Z2112 106) 121),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z295,(R Z5044 u14 14),Z295,Z295⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5821,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R Z2426 u63 63),Z3591⟩,⟨⟨Z599,Z5253,Z599,Z599⟩,⟨Z1741,Z6831,Z1741,Z1741⟩,Z2646,Z3879⟩,⟨⟨(R u65 Z854 65),Z5499,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u54 54),(R Z7586 u52 52),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u127 Z2869 127),Z4422⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4967 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5674,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 Z2198 44),Z3353⟩,⟨⟨(R u71 Z331 71),(R Z5109 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1504 62),Z5866,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2489,Z3735⟩,⟨⟨Z651,Z5307,Z651,Z651⟩,⟨Z1794,Z6910,Z1794,Z1794⟩,Z2703,(R Z4100 u14 14)⟩,⟨⟨Z938,Z5529,Z938,Z938⟩,⟨Z1975,(R Z7688 u28 28),Z1975,Z1975⟩,(R u57 Z2936 57),Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4987 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1229 u84 84),Z5696,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2295,Z3415⟩,⟨⟨(R u71 Z363 71),(R Z5176 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1614,Z6723,Z1614,Z1614⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R u71 Z733 71),Z5443,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u44 Z1827 44),(R (R Z7132 u28 28) u74 74),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2766 u125 125),(R Z4182 u84 84)⟩,⟨⟨Z1044,Z5566,Z1044,Z1044⟩,⟨(R u71 Z2021 71),(R Z7762 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2970 57) 62),Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5010 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1316 90),Z5748,(R u90 Z1316 90),(R u90 Z1316 90)⟩,Z2348,Z3512⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z5226,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u1 Z1672 1),Z6757,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2607 u122 122),Z3841⟩,⟨⟨(R u76 Z796 76),Z5476,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1871,(R Z7333 u28 28),Z1871,Z1871⟩,Z2826,Z4354⟩,⟨⟨Z1082,Z5592,Z1082,Z1082⟩,Z2068,Z3071,(R (R Z4910 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4953 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z5634,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2121 121),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z318 71),(R Z5049 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1433 90),Z5832,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u127 Z2437 127),Z3614⟩,⟨⟨Z625,Z5281,Z625,Z625⟩,⟨(R u106 Z1749 106),(R Z6843 u28 28),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2656,Z3947⟩,⟨⟨Z877,Z5504,Z877,Z877⟩,⟨Z1957,(R Z7592 u28 28),Z1957,Z1957⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4462⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4972 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5680,Z1193,Z1193⟩,Z2228,Z3373⟩,⟨⟨(R u7 Z335 7),(R Z5125 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z6407,Z1554,Z1554⟩,(R Z2504 u128 128),Z3756⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5419,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1805,(R Z6982 u28 28),Z1805,Z1805⟩,(R Z2716 u84 84),(R Z4136 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5538,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z7713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2942 57),Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4993 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1234 u84 84),Z5718,(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2320,Z3424⟩,⟨⟨(R u71 Z367 71),(R Z5187 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1630 u64 64),(R Z6731 u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2556,Z3805⟩,⟨⟨(R u71 Z745 71),Z5448,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1836 44),(R Z7205 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2771 u125 125),Z4218⟩,⟨⟨Z1056,Z5573,Z1056,Z1056⟩,⟨Z2038,(R Z7801 u52 52),Z2038,Z2038⟩,(R u57 Z3022 57),Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5027 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5796,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,(R u126 Z2377 126),Z3524⟩,⟨⟨Z493,Z5231,Z493,Z493⟩,⟨(R u65 Z1695 65),Z6772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2612 u122 122),Z3860⟩,⟨⟨(R u76 Z802 76),Z5481,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1903,(R Z7491 u28 28),Z1903,Z1903⟩,Z2852,Z4362⟩,⟨⟨(R Z1100 u54 54),Z5601,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2073,(R u62 (R u57 Z3129 57) 62),(R (R Z4918 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4958 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),Z5645,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2128 121),Z3323⟩,⟨⟨(R u71 Z322 71),(R Z5071 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1470,Z5839,Z1470,Z1470⟩,(R u127 Z2444 127),Z3619⟩,⟨⟨Z632,Z5289,Z632,Z632⟩,⟨Z1754,(R Z6861 u52 52),Z1754,Z1754⟩,Z2663,(R Z4068 u14 14)⟩,⟨⟨(R u90 Z907 90),Z5514,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1963,Z7613,Z1963,Z1963⟩,Z2916,Z4483⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4977 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,Z5685,Z1200,Z1200⟩,(R Z2237 u108 108),Z3382⟩,⟨⟨(R u7 Z339 7),(R Z5158 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u127 Z1586 127),(R Z6495 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u57 Z2509 57),Z3776⟩,⟨⟨(R u7 Z707 7),Z5426,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1816,(R Z7020 u52 52),Z1816,Z1816⟩,(R Z2740 u54 54),(R Z4158 u84 84)⟩,⟨⟨Z973,Z5553,Z973,Z973⟩,⟨(R u7 Z1996 7),(R Z7732 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2955 121),Z4602⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4997 u14 14),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1251 57),Z5729,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2332,Z3445⟩,⟨⟨(R u1 Z389 1),Z5209,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1649,(R Z6741 u74 74),Z1649,Z1649⟩,(R Z2585 u54 54),Z3825⟩,⟨⟨(R u71 Z751 71),Z5456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1856,(R Z7238 u28 28),Z1856,Z1856⟩,(R u126 Z2807 126),Z4316⟩,⟨⟨Z1070,Z5578,Z1070,Z1070⟩,⟨Z2046,(R Z7821 u52 52),Z2046,Z2046⟩,(R u127 (R u121 Z3045 121) 127),Z4704⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5033 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1363 u28 28),Z5803,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 (R u106 Z2386 106) 126),Z3531⟩,⟨⟨(R u76 Z520 76),Z5240,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1703 65),Z6799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2632,Z3866⟩,⟨⟨(R u1 Z823 1),Z5486,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z7515,Z1919,Z1919⟩,(R u127 Z2856 127),Z4392⟩,⟨⟨Z1112,Z5617,Z1112,Z1112⟩,Z2077,(R u62 Z3193 62),(R Z4924 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4962 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),Z5655,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u106 (R Z2187 u74 74) 106) u122 122),Z3339⟩,⟨⟨(R u71 Z327 71),(R Z5098 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5855,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u44 Z2459 44),Z3672⟩,⟨⟨Z646,Z5299,Z646,Z646⟩,⟨(R u106 Z1758 106),(R Z6867 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2695,(R Z4088 u14 14)⟩,⟨⟨Z917,Z5519,Z917,Z917⟩,⟨Z1969,(R Z7633 u28 28),Z1969,Z1969⟩,(R Z2925 u128 128),Z4494⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4983 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1217,Z5691,Z1217,Z1217⟩,(R u44 Z2247 44),Z3388⟩,⟨⟨(R u7 Z343 7),(R Z5166 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u127 Z1594 127),(R Z6527 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2538 121),Z3783⟩,⟨⟨(R u7 Z716 7),Z5434,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u44 Z1820 44),(R (R Z7105 u52 52) u74 74),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2757,(R Z4172 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5561,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z7749 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121),Z4624⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5003 u14 14),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5734,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2344 u125 125),Z3470⟩,⟨⟨(R u65 Z428 65),Z5218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6747 u74 74),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2596,Z3829⟩,⟨⟨(R u76 Z785 76),Z5462,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1867,Z7265,Z1867,Z1867⟩,(R u126 Z2815 126),Z4342⟩,⟨⟨Z1075,Z5584,Z1075,Z1075⟩,Z2061,(R u127 (R u121 Z3056 121) 127),(R (R Z4904 u14 14) u84 84)⟩⟩,⟨⟨⟨Z290,(R Z5038 u14 14),Z290,Z290⟩,⟨Z1391,Z5814,Z1391,Z1391⟩,(R u126 (R u106 Z2393 106) 126),Z3574⟩,⟨⟨(R u76 Z589 76),Z5244,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1724,(R Z6816 u52 52),Z1724,Z1724⟩,Z2640,Z3875⟩,⟨⟨(R u65 Z847 65),Z5492,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7547,Z1924,Z1924⟩,(R u127 Z2862 127),Z4404⟩,⟨⟨Z1121,Z5621,Z1121,Z1121⟩,Z2081,(R u127 Z3254 127),(R Z4929 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4934 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z5630,Z1129,Z1129⟩,(R u121 (R u106 Z2115 106) 121),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z296,(R Z5045 u14 14),Z296,Z296⟩,⟨(R u90 Z1424 90),Z5826,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u127 Z2430 127),Z3594⟩,⟨⟨Z615,Z5256,Z615,Z615⟩,⟨(R u106 Z1743 106),Z6832,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2647,Z3881⟩,⟨⟨(R u65 Z856 65),Z5500,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z7587,Z1951,Z1951⟩,Z2874,Z4434⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4968 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z5675,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2204,Z3355⟩,⟨⟨(R u71 Z332 71),(R Z5110 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1509 62),Z5869,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2495,Z3738⟩,⟨⟨Z680,Z5308,Z680,Z680⟩,⟨Z1796,(R Z6949 u28 28),Z1796,Z1796⟩,Z2704,(R Z4108 u14 14)⟩,⟨⟨Z940,Z5530,Z940,Z940⟩,⟨Z1976,(R Z7692 u28 28),Z1976,Z1976⟩,(R u57 Z2938 57),Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4988 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1230 u84 84),Z5700,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2304,Z3417⟩,⟨⟨(R u71 Z364 71),(R Z5179 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1627 u28 28),Z6724,(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R u121 Z2548 121),Z3792⟩,⟨⟨(R u71 Z739 71),Z5445,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u44 Z1829 44),(R Z7153 u74 74),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2767 u125 125),(R Z4184 u84 84)⟩,⟨⟨Z1049,Z5567,Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R (R Z7768 u28 28) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5021 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5790,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u62 Z2351 62),Z3515⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),Z5228,(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u65 Z1689 65),Z6759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2608 u122 122),Z3854⟩,⟨⟨(R u76 Z797 76),Z5477,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1873,(R Z7357 u28 28),Z1873,Z1873⟩,Z2831,Z4355⟩,⟨⟨Z1084,Z5594,Z1084,Z1084⟩,Z2070,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4912 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4954 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5636,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2123 121),Z3317⟩,⟨⟨(R u71 Z319 71),(R Z5052 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5833,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u127 Z2439 127),Z3615⟩,⟨⟨Z628,Z5283,Z628,Z628⟩,⟨Z1750,(R (R Z6846 u28 28) u52 52),Z1750,Z1750⟩,Z2660,(R Z4056 u14 14)⟩,⟨⟨(R u90 Z895 90),Z5506,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1959,(R (R Z7595 u28 28) u52 52),Z1959,Z1959⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4464⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4973 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,Z5682,Z1195,Z1195⟩,Z2230,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z5130 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1559,(R Z6441 u52 52),Z1559,Z1559⟩,(R (R Z2505 u108 108) u128 128),Z3757⟩,⟨⟨(R Z702 u94 94),Z5422,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1813,(R Z6990 u52 52),Z1813,Z1813⟩,(R Z2717 u84 84),(R Z4142 u84 84)⟩,⟨⟨(R Z968 u84 84),Z5539,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z7715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2944 57),Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4994 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1235,Z5726,Z1235,Z1235⟩,Z2323,Z3425⟩,⟨⟨(R u71 Z368 71),(R Z5188 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6733 u74 74),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2560,Z3806⟩,⟨⟨(R u71 Z746 71),Z5450,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1845,Z7208,Z1845,Z1845⟩,(R u126 Z2800 126),Z4226⟩,⟨⟨Z1058,Z5574,Z1058,Z1058⟩,⟨Z2041,Z7803,Z2041,Z2041⟩,(R u57 Z3032 57),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5029 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,Z5798,Z1341,Z1341⟩,(R u126 (R u106 Z2380 106) 126),Z3527⟩,⟨⟨Z512,Z5232,Z512,Z512⟩,⟨(R u65 Z1698 65),Z6786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2625,Z3861⟩,⟨⟨(R u76 Z803 76),Z5482,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1905,Z7494,Z1905,Z1905⟩,(R u127 Z2853 127),Z4364⟩,⟨⟨(R Z1102 u54 54),Z5602,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2074,(R u62 (R u57 Z3130 57) 62),(R (R Z4919 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4959 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),Z5648,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R u106 Z2183 106) u108 108) u122 122),Z3326⟩,⟨⟨(R u71 Z324 71),(R Z5091 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1485,Z5841,Z1485,Z1485⟩,(R u127 Z2446 127),Z3620⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨(R u106 Z1755 106),Z6863,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2664,(R Z4072 u14 14)⟩,⟨⟨(R u90 Z908 90),Z5515,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1965,(R Z7616 u52 52),Z1965,Z1965⟩,Z2917,Z4484⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4979 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1202,Z5687,Z1202,Z1202⟩,(R Z2238 u108 108),Z3384⟩,⟨⟨(R u7 Z340 7),(R Z5159 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u127 Z1588 127),Z6509,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u57 Z2512 57),Z3778⟩,⟨⟨(R u7 Z710 7),Z5427,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z7042 u74 74),Z1817,Z1817⟩,(R Z2741 u54 54),(R Z4162 u84 84)⟩,⟨⟨Z976,Z5554,Z976,Z976⟩,⟨(R u71 Z2007 71),(R Z7736 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121),Z4610⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4998 u14 14),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5730,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2334,Z3446⟩,⟨⟨(R u1 Z392 1),Z5210,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1653 u94 94),(R Z6743 u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2586 u52 52) u54 54),Z3826⟩,⟨⟨Z758,Z5457,Z758,Z758⟩,⟨Z1857,Z7241,Z1857,Z1857⟩,(R u126 Z2809 126),Z4322⟩,⟨⟨Z1072,Z5579,Z1072,Z1072⟩,⟨Z2047,(R Z7825 u52 52),Z2047,Z2047⟩,(R u121 Z3047 121),Z4716⟩⟩,⟨⟨⟨Z270,(R Z5034 u14 14),Z270,Z270⟩,⟨(R Z1364 u28 28),Z5805,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2388 126),Z3534⟩,⟨⟨(R u76 Z523 76),Z5241,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z6804 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2634 u52 52),Z3868⟩,⟨⟨(R u65 Z840 65),Z5488,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1920,(R Z7520 u52 52),Z1920,Z1920⟩,Z2858,Z4394⟩,⟨⟨Z1114,Z5618,Z1114,Z1114⟩,Z2078,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R Z4925 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4963 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5656,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),Z3341⟩,⟨⟨(R u71 Z328 71),(R Z5100 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5858,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2469,Z3675⟩,⟨⟨Z647,Z5301,Z647,Z647⟩,⟨Z1761,Z6868,Z1761,Z1761⟩,Z2697,(R Z4092 u14 14)⟩,⟨⟨Z922,Z5521,Z922,Z922⟩,⟨Z1971,(R Z7646 u28 28),Z1971,Z1971⟩,(R Z2926 u128 128),Z4498⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4984 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1223,Z5693,Z1223,Z1223⟩,(R u44 Z2248 44),Z3390⟩,⟨⟨(R u7 Z344 7),(R Z5170 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u127 Z1595 127),Z6529,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2541 121),Z3784⟩,⟨⟨(R u7 Z719 7),Z5438,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z7121 u74 74),Z1822,Z1822⟩,Z2758,(R Z4174 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5562,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z7754 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121),Z4650⟩⟩,⟨⟨⟨Z194,(R Z5006 u14 14),Z194,Z194⟩,⟨(R u121 Z1274 121),Z5736,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2345 u125 125),Z3471⟩,⟨⟨(R u65 Z430 65),Z5219,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6749,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2598,Z3830⟩,⟨⟨Z787,Z5473,Z787,Z787⟩,⟨(R Z1868 u108 108),Z7273,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z2816 126),Z4348⟩,⟨⟨Z1076,Z5589,Z1076,Z1076⟩,Z2062,(R u127 (R u121 Z3057 121) 127),(R (R Z4907 u14 14) u84 84)⟩⟩,⟨⟨⟨Z291,(R Z5039 u14 14),Z291,Z291⟩,⟨Z1392,Z5817,Z1392,Z1392⟩,(R u126 Z2394 126),Z3575⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z5245,(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,⟨(R Z1734 u42 42),Z6817,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2642,Z3876⟩,⟨⟨(R u65 Z849 65),Z5494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R Z7568 u28 28),Z1925,Z1925⟩,(R u127 Z2865 127),Z4408⟩,⟨⟨(R Z1124 u94 94),Z5623,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2082,(R u127 Z3255 127),(R Z4930 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),Z5632,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 (R u106 Z2117 106) 121),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z304 7),(R Z5047 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1430 76),Z5829,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u127 Z2433 127),Z3610⟩,⟨⟨(R Z620 u14 14),Z5266,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1744,(R Z6837 u52 52),Z1744,Z1744⟩,Z2649,Z3918⟩,⟨⟨Z859,Z5501,Z859,Z859⟩,⟨Z1954,(R Z7589 u28 28),Z1954,Z1954⟩,Z2878,Z4442⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4970 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1175 71),Z5676,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2207,Z3357⟩,⟨⟨(R u71 Z333 71),(R Z5111 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 Z1515 62),(R Z6195 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2501 u108 108) u128 128),Z3739⟩,⟨⟨Z693,Z5310,Z693,Z693⟩,⟨Z1797,(R Z6961 u28 28),Z1797,Z1797⟩,Z2713,(R Z4112 u14 14)⟩,⟨⟨(R Z964 u84 84),Z5534,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z7695 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57),Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4989 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1231 u84 84),Z5703,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2316,Z3420⟩,⟨⟨(R u71 Z365 71),(R Z5181 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6729 u52 52),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u121 Z2550 121),Z3801⟩,⟨⟨(R u71 Z740 71),Z5446,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1831,(R Z7155 u74 74),Z1831,Z1831⟩,(R Z2769 u125 125),Z4200⟩,⟨⟨Z1053,Z5568,Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z7769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5023 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5791,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,(R u62 Z2356 62),Z3521⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),Z5229,(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨(R u65 Z1692 65),(R Z6762 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2610 u122 122),Z3858⟩,⟨⟨Z800,Z5478,Z800,Z800⟩,⟨Z1879,(R (R Z7360 u28 28) u52 52),Z1879,Z1879⟩,(R Z2850 u63 63),Z4356⟩,⟨⟨Z1088,Z5596,Z1088,Z1088⟩,Z2071,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z4914 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4955 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5639,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2125 121),Z3319⟩,⟨⟨(R u71 Z320 71),(R Z5054 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,Z5835,Z1461,Z1461⟩,(R u127 Z2441 127),Z3616⟩,⟨⟨Z629,Z5286,Z629,Z629⟩,⟨(R u106 Z1752 106),Z6849,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2661,(R Z4062 u14 14)⟩,⟨⟨Z897,Z5509,Z897,Z897⟩,⟨Z1961,(R Z7603 u52 52),Z1961,Z1961⟩,Z2910,Z4478⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4975 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1197,Z5683,Z1197,Z1197⟩,Z2233,Z3376⟩,⟨⟨(R u7 Z337 7),(R Z5136 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1579 u63 63),(R Z6443 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2506 u108 108) u128 128),Z3763⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5423,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1814,(R Z6996 u28 28),Z1814,Z1814⟩,(R Z2718 u84 84),(R Z4146 u84 84)⟩,⟨⟨Z969,Z5540,Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z7716 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57),Z4598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4995 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),Z5727,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2325,Z3428⟩,⟨⟨(R u71 Z369 71),(R Z5190 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1638,(R Z6735 u74 74),Z1638,Z1638⟩,(R (R Z2581 u52 52) u54 54),Z3823⟩,⟨⟨(R u71 Z748 71),Z5452,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1847,Z7216,Z1847,Z1847⟩,(R u126 Z2803 126),Z4238⟩,⟨⟨Z1064,Z5575,Z1064,Z1064⟩,⟨Z2042,(R Z7810 u52 52),Z2042,Z2042⟩,(R u57 Z3033 57),Z4696⟩⟩,⟨⟨⟨Z247,(R Z5030 u14 14),Z247,Z247⟩,⟨Z1353,Z5800,Z1353,Z1353⟩,(R u126 Z2382 126),Z3528⟩,⟨⟨(R Z514 u12 12),Z5233,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),Z6794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2629,Z3862⟩,⟨⟨Z804,Z5484,Z804,Z804⟩,⟨Z1909,(R Z7499 u52 52),Z1909,Z1909⟩,Z2854,Z4374⟩,⟨⟨Z1103,Z5604,Z1103,Z1103⟩,Z2075,(R u62 (R u57 Z3131 57) 62),(R Z4922 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4960 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),Z5650,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),Z3333⟩,⟨⟨(R u71 Z325 71),(R Z5095 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z5845,Z1487,Z1487⟩,Z2449,Z3641⟩,⟨⟨Z637,Z5292,Z637,Z637⟩,⟨(R u106 Z1756 106),Z6864,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2665,(R Z4080 u14 14)⟩,⟨⟨(R u90 Z910 90),Z5516,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1966,(R Z7621 u52 52),Z1966,Z1966⟩,Z2920,Z4486⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4980 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1205,Z5688,Z1205,Z1205⟩,(R Z2239 u108 108),Z3385⟩,⟨⟨(R u7 Z341 7),(R Z5163 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u127 Z1589 127),Z6513,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u57 Z2518 57),Z3780⟩,⟨⟨(R u7 Z713 7),Z5429,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z7046 u74 74),Z1818,Z1818⟩,(R Z2744 u54 54),(R Z4166 u84 84)⟩,⟨⟨Z982,Z5557,Z982,Z982⟩,⟨(R u71 Z2010 71),(R (R Z7739 u28 28) u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121),Z4614⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4999 u14 14),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5732,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2336,Z3447⟩,⟨⟨(R u1 Z398 1),Z5213,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6745 u74 74),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2589,Z3827⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5458,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1860,(R Z7246 u52 52),Z1860,Z1860⟩,(R u126 Z2812 126),Z4334⟩,⟨⟨Z1073,Z5581,Z1073,Z1073⟩,⟨Z2050,(R Z7830 u52 52),Z2050,Z2050⟩,(R u121 Z3048 121),Z4722⟩⟩,⟨⟨⟨Z288,(R Z5036 u14 14),Z288,Z288⟩,⟨Z1378,Z5809,Z1378,Z1378⟩,(R u126 Z2390 126),Z3550⟩,⟨⟨Z545,Z5242,Z545,Z545⟩,⟨Z1706,(R Z6808 u28 28),Z1706,Z1706⟩,(R Z2635 u52 52),Z3873⟩,⟨⟨(R u65 Z843 65),Z5489,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1921,(R Z7525 u28 28),Z1921,Z1921⟩,(R u127 Z2859 127),Z4396⟩,⟨⟨Z1115,Z5619,Z1115,Z1115⟩,Z2079,(R u126 Z3207 126),(R Z4926 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4964 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2194 44),Z3351⟩,⟨⟨(R u71 Z329 71),(R Z5107 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5860,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u44 Z2472 44),Z3677⟩,⟨⟨Z649,Z5304,Z649,Z649⟩,⟨Z1773,(R Z6876 u52 52),Z1773,Z1773⟩,Z2698,(R Z4094 u14 14)⟩,⟨⟨Z924,Z5524,Z924,Z924⟩,⟨Z1973,(R Z7647 u28 28),Z1973,Z1973⟩,(R Z2928 u128 128),Z4502⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4985 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1224,Z5694,Z1224,Z1224⟩,(R u44 Z2250 44),Z3412⟩,⟨⟨(R u71 Z361 71),(R Z5172 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1600,(R Z6549 u28 28),Z1600,Z1600⟩,(R u121 Z2542 121),Z3786⟩,⟨⟨(R u7 Z722 7),Z5439,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u44 Z1823 44),(R (R Z7126 u52 52) u74 74),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2761,(R Z4176 u84 84)⟩,⟨⟨Z1023,Z5563,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z7757 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5008 u14 14),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),Z5741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2346 u125 125),Z3501⟩,⟨⟨(R u65 Z431 65),Z5220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,Z6751,Z1659,Z1659⟩,Z2602,Z3833⟩,⟨⟨(R u76 Z791 76),Z5474,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1869 u108 108),(R Z7276 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z2818 126),Z4352⟩,⟨⟨Z1077,Z5590,Z1077,Z1077⟩,Z2064,(R u121 Z3058 121),(R (R Z4908 u14 14) u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5040 u14 14),Z293,Z293⟩,⟨Z1393,Z5818,Z1393,Z1393⟩,Z2401,Z3579⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z5250,(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,⟨Z1739,Z6822,Z1739,Z1739⟩,Z2644,Z3877⟩,⟨⟨(R u65 Z851 65),Z5496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1933,(R Z7578 u28 28),Z1933,Z1933⟩,(R u127 Z2866 127),Z4412⟩,⟨⟨(R Z1126 u94 94),Z5625,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2083,(R u127 Z3256 127),(R Z4931 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18882 ok18882)
