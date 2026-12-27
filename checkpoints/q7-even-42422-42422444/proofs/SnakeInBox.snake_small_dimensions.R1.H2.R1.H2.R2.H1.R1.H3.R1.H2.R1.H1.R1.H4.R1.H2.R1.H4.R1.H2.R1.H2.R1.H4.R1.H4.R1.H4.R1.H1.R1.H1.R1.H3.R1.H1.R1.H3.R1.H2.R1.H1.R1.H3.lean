import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s27910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 1080989262411497496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634004080183119200394) (lf 1144039658134208570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762365821102) (lf 720657309608706068) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1138699) (lf 109955994976263) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 1117019159478976540) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685190164) (lf 8486511200076538052698) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3113076) (lf 6051252716781923729434) (lf 3113076) (lf 3113076))) (node (node (lf 1204243) (lf 126453166161978) (lf 1204243) (lf 1204243)) (node (lf 1414162721943142426) (lf 123151745237044) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321423) (lf 7453160220494521352200) (lf 15101321423) (lf 15101321423)) (node (lf 3211553) (lf 909817291662245924) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 2953019416) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293521) (lf 999910180299456586) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204359) (lf 3892510731) (lf 1204359) (lf 1204359)) (node (lf 12416508041) (lf 136347495268380) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 8486484168583169130568) (lf 1695823) (lf 1695823)) (node (lf 1974448) (lf 101165002522644) (lf 1974448) (lf 1974448))) (node (node (lf 81000834017453136398098442) (lf 9328607284) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686353) (lf 981884780365135916) (lf 16174686353) (lf 16174686353)) (node (lf 16577667223) (lf 8855464099248444571744) (lf 16577667223) (lf 16577667223)) (node (lf 3187075) (lf 101165405175834) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465171) (lf 1080973871060746312) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200551833759) (lf 981896874993221684) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 7305658325498614562824) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 8191264187117543702566) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 100059182432280) (lf 6375858207) (lf 6375858207)) (node (lf 12027628456416746422278) (lf 8486457137089800208438) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454227529) (lf 6051225687487578062860) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440993) (lf 8191264200311683235902) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 126453166161944) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1035927976698888220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 8855491107652069310536) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 118757188763668) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 128651921014836) (lf 1187975) (lf 1187975)) (node (lf 34638307680295) (lf 954875276826345516) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 909801899371872264) (lf 16711950553) (lf 16711950553)) (node (lf 3260681) (lf 7453277327278972731424) (lf 3260681) (lf 3260681))) (node (node (lf 30238247673875) (lf 1008926172358901850) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033746499) (lf 1026940568519524404) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 101164197412872) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 972888581595545642) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 1080963973643681816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259986953) (lf 9371972910223507357750) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857656139946) (lf 7453277316283856453644) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457387) (lf 999907975907491910) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 109960491499548) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1026937269984591900) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 118759605059606) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 954863182198259723) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 1080990361923141676) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 111058526994506) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 8781559994178788212768) (lf 3227927) (lf 3227927))) (node (node (lf 32437673631771) (lf 1117015862219309152) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 1144039658134208564) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369781412) (lf 909801896888844296) (lf 15369781412) (lf 15369781412)) (node (lf 3178821) (lf 909823888732012592) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 1144024264971190296) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 1008918473160097850) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735787) (lf 6493929535256949604372) (lf 140203907735787) (lf 140203907735787)) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 9059893259) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 1117019159478976536) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 1117024657037197370) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 738671708118220820) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 614411) (lf 116557292929068) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1117024657037197340) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 9150612001129799385178) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563640382) (lf 7305631313796454940698) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5570256915) (lf 136347495383047) (lf 5570256915) (lf 5570256915)) (node (lf 69823216705591) (lf 131948912001076) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862815) (lf 7305604282303086018568) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 7453250308979743342630) (lf 3195173) (lf 3195173))) (node (node (lf 1279038238836817932) (lf 125351036682264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 8486403093894271664182) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 7010429357724455305228) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490133) (lf 12348883024) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597579) (lf 112159246352408) (lf 1597579) (lf 1597579)) (node (lf 12416589961) (lf 119852807651356) (lf 12416589961) (lf 12416589961)) (node (lf 7449747535) (lf 9371927884122838220872) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7305766418486741418004) (lf 974947) (lf 974947))) (node (node (lf 112159850864778) (lf 116557292929076) (lf 112159850864778) (lf 112159850864778)) (node (lf 3557187619) (lf 1144014369366392876) (lf 3557187619) (lf 3557187619)) (node (lf 16577716375) (lf 8855473108646722584676) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 7453376403172240179226) (lf 3260675) (lf 3260675))) (node (node (lf 46732801155093) (lf 1117004865827602443) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564833) (lf 1053954470104891444) (lf 1564833) (lf 1564833)) (node (lf 123709958062240) (lf 8781397851398063046664) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457325) (lf 118758396723238) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 123151745187864) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 8486484158687564480566) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 7453178237092054122508) (lf 1925227) (lf 1925227)) (node (lf 3375461) (lf 891820483728162884) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 10000343173) (lf 10000343173)) (node (lf 95668988559498) (lf 116553870163996) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750412361) (lf 9372062992111659581512) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 6272613643467817746454) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 136348502523956) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 1117004865827602476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454554312) (lf 76973666336780) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 7453340377673756033056) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856673923078) (lf 1053962168901124186) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13356277955) (lf 1117012562409111604) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 855758702970912776) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 118758665158698) (lf 3440955) (lf 3440955))) (node (node (lf 123156108132496) (lf 116553870163992) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874249) (lf 8855491097756464660534) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999)) (node (lf 3342703) (lf 118760812642378) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 125353654517788) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 1144030862041055260) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 9150593983432754987092) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 882787997316579350) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 900819985864507444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7453250307880231714852) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 1117018059967332363) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128261) (lf 1144040757645852724) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 8781559980984648679432) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 909831590682116158) (lf 3227975) (lf 3227975))) (node (node (lf 29140078338053) (lf 1026937269984591896) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979639883) (lf 1117009263874179130) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735759) (lf 972859992816402452) (lf 140203907735759) (lf 140203907735759)) (lf 3506553)))) (node (node (node (node (lf 548883) (lf 9059926040) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 1117024657037197336) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 8043735289215570313288) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792662138960) (lf 828755799856988180) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1663115) (lf 136347495268359) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 116553870114860) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 9371981937213971415130) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310388927) (lf 7453223280784909303834) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 139646432919563) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070564040734) (lf 981894675969933364) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612367) (lf 6272613635771236352008) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 139646432673816) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 9371846809433940754486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 666609716033650700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 122058139566174) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 128649974415388) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989319) (lf 8634103157169387765832) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 891794097059708948) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 119852807651339) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 136347495383084) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621060246) (lf 9372026978707803340900) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3449251) (lf 8191264180520473935898) (lf 3449251) (lf 3449251))) (node (node (lf 83418980732527781374738436) (lf 1026937272601968724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515697) (lf 1008922871206674484) (lf 1515697) (lf 1515697)) (node (lf 1859683) (lf 8781415865796572561416) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 101166478917674) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 131948911951896) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 8412724203990356328502) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545428901930) (lf 7453205258689818394636) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 118760409989188) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 9060057116) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 981894675969933340) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 9150593979034708475980) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 972865490508840982) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 100059450884107) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 1117009263874179116) (lf 105015777091751) (lf 105015777091751)) (node (lf 50033349713947) (lf 909818392046288934) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 7453376406470775062560) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 1144034161180262490) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 1053965465221333044) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264581) (lf 972885280778911752) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162431) (lf 1071957878195994672) (lf 3162431) (lf 3162431))) (node (node (lf 2886000675) (lf 131948912001048) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 918844280247222330) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856897103) (lf 7453367388276404027404) (lf 62129856897103) (lf 62129856897103)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 136348502523932) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 1080987063388209180) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 891795196571336726) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5436219409) (lf 1053942377691824182) (lf 5436219409) (lf 5436219409)) (node (lf 1515703) (lf 1026920777309929524) (lf 1515703) (lf 1515703)) (node (lf 69825498701855) (lf 7453151213295266594824) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 101166076461092) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897477251082) (lf 1117019160485757030) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853827) (lf 1117024657037197364) (lf 117111478853827) (lf 117111478853827)) (node (lf 56631493189671) (lf 1071931485487497224) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 107764488405060) (lf 3457353) (lf 3457353))) (node (node (lf 10773348927598900822020) (lf 1144030862041055256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385855918090) (lf 1026943867054456890) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994799) (lf 6493947549655459119124) (lf 131407411994799) (lf 131407411994799)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 9060122648) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 109955994976284) (lf 12416508069) (lf 12416508069)) (node (lf 13758972100) (lf 8855392028460266979400) (lf 13758972100) (lf 13758972100)) (node (lf 1974510) (lf 7453277320681902964756) (lf 1974510) (lf 1974510))) (node (node (lf 42334217805837) (lf 100064618266676) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 131948911951916) (lf 16174686383) (lf 16174686383)) (node (lf 14564352151) (lf 9150666044325327929434) (lf 14564352151) (lf 14564352151)) (node (lf 140204243271870) (lf 7453250302382673575962) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013756563) (lf 1026930672914726919) (lf 12013756563) (lf 12013756563)) (node (lf 17114325175) (lf 1053952271081603124) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161129118) (lf 720650712538939400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 891803991053746214) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 112155286667288) (lf 4228112411) (lf 4228112411)) (node (lf 43435608825923) (lf 9150503894947532996662) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642343) (lf 8781316788803793485836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3318163) (lf 891817185193279550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 123151744958475) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 900819985864507420) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972619) (lf 8634112164368642523208) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 909808495569223700) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 125353654517812) (lf 647199) (lf 647199)) (node (lf 1387172460461703188) (lf 1035937872303685676) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272277) (lf 9372063008604333998182) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 7453223284083444187168) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 116558232961156) (lf 116558232961156)) (node (lf 104465954111648) (lf 1080980466318344244) (lf 104465954111648) (lf 104465954111648)) (node (lf 6913024067) (lf 891813890416492552) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 7453367404769078444074) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 900819985864507416) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 9371954895824997842998) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962027) (lf 828755799320117260) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342697) (lf 118760544010310) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 9328558108) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 1080973869248479260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192721) (lf 9150666036628746534988) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 972870988067061782) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 900819985864507403) (lf 1695919) (lf 1695919)) (node (lf 135802102669463) (lf 1144034160575987756) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 12348989520) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 909815091028377632) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 1080987064931844192) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 1035953265466703924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604253569890156580) (lf 972886380290555912) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309887) (lf 891809490222497840) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 1035937872303685656) (lf 15235063971) (lf 15235063971)) (node (lf 110514207752328) (lf 1026930672914726970) (lf 110514207752328) (lf 110514207752328)) (node (lf 110621361578709332567638062) (lf 8191264172823892541452) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3473779))) (node (node (node (lf 9731907717) (lf 9328558124) (lf 9731907717) (lf 9731907717)) (node (lf 11879702695) (lf 1080989262411497500) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 9150639019429028773972) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 909809595080851478) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805715081) (lf 119852807700491) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 1116992771199516724) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 6272568599774962565128) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3440925) (lf 7453376408669798318116) (lf 3440925) (lf 3440925))) (node (node (lf 119857371897994) (lf 1117024658043895920) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377182403) (lf 1008906378532044854) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 108864000032838) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 1026943867054456856) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 1144037459110920250) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452463) (lf 6125039689778361270292) (lf 140203773452463) (lf 140203773452463)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 1117018059967332376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058123378647646346) (lf 1117019159478976570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9372026984762097385646) (lf 972865490374623252) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 106507) (lf 109960223064108) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 1144040757645852700) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 8855446081551400173658) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 6272613645666841002010) (lf 2089087) (lf 2089087))) (node (node (lf 1543675923) (lf 128652189450298) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 125351036928052) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 675614716265152520) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 8781559996377811468324) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 3489890328) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 8043681236124437119030) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 111063023288394) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 9328607256) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 139646432804892) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 8634058121173113978952) (lf 5436465227) (lf 5436465227)) (node (lf 974965) (lf 118759605043220) (lf 974965) (lf 974965))) (node (node (lf 112709673787525) (lf 109960223064116) (lf 112709673787525) (lf 112709673787525)) (node (lf 1466419) (lf 1035927976698888236) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 9371972933313251541088) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 101165405372442) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 1117002667811340360) (lf 46731190509587) (lf 46731190509587)) (node (lf 1144019320927797406) (lf 1008918473160097844) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 193520556703776) (lf 7453232278088559411208) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326251) (lf 909818391173873702) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 3892740120) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8855392018564662329398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473761) (lf 909831585313407038) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 128652189450264) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1080963973643681820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523156041) (lf 9150639012831959007304) (lf 44535523156041) (lf 44535523156041)) (node (lf 135255098540210) (lf 1071938082557460500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302673) (lf 128652189450292) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 1026932871938015276) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 666609718516678668) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 909828290536620064) (lf 3293449) (lf 3293449))) (node (node (lf 30238650343447) (lf 1008926169741606923) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570617411) (lf 1035947767908483124) (lf 5570617411) (lf 5570617411)) (node (lf 15772475619) (lf 1071957875511640072) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 8191264189316566958122) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164884619280) (lf 1116992771199516696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729796874309) (lf 8634112154473037873206) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857655943338) (lf 882806691430170636) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539307) (lf 118760812445770) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 116557292929052) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035944469373550620) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 1071957876451164182) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 954863185889493046) (lf 3288473613) (lf 3288473613)) (node (lf 135801968320663) (lf 1117019159478976556) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 14496473168) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277079) (lf 87967910199328) (lf 3277079) (lf 3277079))) (node (node (lf 32437539397651) (lf 1144037459715145824) (lf 32437539397651) (lf 32437539397651)) (node (lf 55530505183301) (lf 1053968763756265524) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909249589412) (lf 972888579313844232) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195205) (lf 118759067615280) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 1117004865827602456) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1080976068271767610) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090831) (lf 828744804740546580) (lf 132507192090831) (lf 132507192090831)) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 9060122635) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1144040757645852696) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1144050653250650170) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 972867689397911572) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155211) (lf 119856096297004) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1144046255204073500) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 9371972930014716657754) (lf 118761551708356) (lf 118761551708356)) (node (lf 1720444884563509310) (lf 7453205266386399789082) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10134659219) (lf 136348502523962) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672799) (lf 136347495383092) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967070927) (lf 7453178234893030866952) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 8781415882289246978086) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305586188) (lf 126450682527768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172896167502018) (lf 8633977046484216512566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 7231790286609372577804) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539285) (lf 130854232637520) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335443) (lf 112159514787864) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 123151745187868) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302214727) (lf 8412724213885960978504) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7453340371076686266388) (lf 974931) (lf 974931))) (node (node (lf 112159649513604) (lf 116553870114827) (lf 112159649513604) (lf 112159649513604)) (node (lf 3557187603) (lf 109955995090988) (lf 3557187603) (lf 3557187603)) (node (lf 16577519767) (lf 9150621013826612281444) (lf 16577519767) (lf 16577519767)) (node (lf 3318163) (lf 891797393983979546) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 1117004867103031372) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819308721) (lf 1080976068271767604) (lf 12819308721) (lf 12819308721)) (node (lf 15101313184) (lf 828755799051681800) (lf 15101313184) (lf 15101313184)) (node (lf 3522861) (lf 7453277332776530870314) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 125351036878872) (lf 10671579287) (lf 10671579287)) (node (lf 13893181639) (lf 8855419040162426601526) (lf 13893181639) (lf 13893181639)) (node (lf 61030076604459) (lf 972862191302819852) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 891820485338775620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 136347495104523) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 123151745237020) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 8855392030659290234956) (lf 62127843434569) (lf 62127843434569)) (node (lf 958517) (lf 828750302432985110) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 136347495333899) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1144026463994478636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 909811794976522266) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 1080983766665396314) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 1144034160575987764) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7305793433487435923464) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 909828291610361904) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 123151745237016) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077006856) (lf 9150666024534118629430) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 62129856929895) (lf 1071957875780075532) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408241) (lf 14496366672) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630343) (lf 126453166161948) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1026940568519524380) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 7453376400973216923670) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 1026920779659116598) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 918834384642424884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 6493920521460625080328) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 8781415881189735350308) (lf 3490073) (lf 3490073))) (node (node (lf 50031738707987) (lf 1117018061242564708) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926090784102505085681668) (lf 1080992560946430004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 118756383260680) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 104465953521726) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 1035944469373550616) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1035947767908483130) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203907735727) (lf 5903651739295679725588) (lf 140203907735727) (lf 140203907735727)) (lf 3539321)))) (node (node (node (node (lf 548899) (lf 9328361496) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1144046255204073496) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 8412670170690432434248) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138928) (lf 7453250299084138692628) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1155085) (lf 136348502523948) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 119852807651372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118761551593620) (lf 8855491117547673960538) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204310257855) (lf 7453232287984164061210) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 954873081494143048) (lf 10403111059) (lf 10403111059)) (node (lf 96114251522628260181950494) (lf 1008916274136809524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 828750301493461000) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 7453340380972290916390) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 3490021400) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 8043699250522946633782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 972858892767887372) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 130854232637544) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 119852807421963) (lf 1089541) (lf 1089541)) (node (lf 101166882275464) (lf 131948911951900) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731143) (lf 8855464086054305038408) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 909808493958610964) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 119856096297012) (lf 385035) (lf 385035)) (node (lf 100067571941522) (lf 918844280247222316) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108004269683425430) (lf 9150639029324633423974) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3482023) (lf 909811794104107034) (lf 3482023) (lf 3482023))) (node (node (lf 10000416900) (lf 1035944471588290644) (lf 10000416900) (lf 10000416900)) (node (lf 1515681) (lf 1026937269984591924) (lf 1515681) (lf 1515681)) (node (lf 6913040483) (lf 7305703361494888349704) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 101166479114282) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 136347495333912) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8486511180285328752694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 972865489837752332) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 909835981749305414) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 9328492572) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1026930672914726940) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 8486529206778466173004) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7453223278585886048278) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 100064886734902) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 1144030862041055276) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 1071950177655177258) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 891800692518862880) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 1144034161448697946) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1080987063388209204) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 882780300735184904) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7453340386469849055280) (lf 3211583) (lf 3211583))) (node (node (lf 11208532131) (lf 136347495383064) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 954873077803057210) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574799) (lf 7453376395475658784780) (lf 69826572574799) (lf 69826572574799)) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 136347495137291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 1117015860944044060) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 9371972926716181774420) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583272) (lf 909809593470238742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9731940489) (lf 1116992772206690358) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1035927976698888244) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 666607517010395144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 7453340379872779288612) (lf 3277083) (lf 3277083))) (node (node (lf 85232590957989897410068490) (lf 1117019160754192486) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 1144046255204073524) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 118756383457288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 909835988728627270) (lf 3195211) (lf 3195211))) (node (node (lf 15369281699) (lf 1026940568519524376) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 1035951066443415610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485263) (lf 828747003763834900) (lf 140203773485263) (lf 140203773485263)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 9328558104) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 112155286667292) (lf 11208532105) (lf 11208532105)) (node (lf 13758972044) (lf 9150539933640156676168) (lf 13758972044) (lf 13758972044)) (node (lf 16175186096) (lf 792714903646765076) (lf 16175186096) (lf 16175186096))) (node (node (lf 80999653353768227677749252) (lf 100059182432267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450129) (lf 136347495333932) (lf 1450129) (lf 1450129)) (node (lf 14967054535) (lf 9372026973210245202010) (lf 14967054535) (lf 14967054535)) (node (lf 140204243140798) (lf 8781415875692177211418) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161240211) (lf 1026930672914726923) (lf 14161240211) (lf 14161240211)) (node (lf 17114325167) (lf 1080973869248479284) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 972865489569316872) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 891803992664358950) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 116553870049304) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 9371864823832450269238) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454243913) (lf 5682272791614206427148) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342687) (lf 891817186803892286) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630585349) (lf 125353386082328) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 954863182198259740) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 8855473093253559795784) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8781559987581718446100) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 126452897726516) (lf 647215) (lf 647215)) (node (lf 11363716796102272647188) (lf 1053952271081603116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 9150666053121420951658) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 7453232291282698944544) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 1117009263874179124) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 909828288926007304) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7453376411968333201450) (lf 3473717) (lf 3473717))) (node (node (lf 53328528777241) (lf 954863182198259736) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7453250294686092181516) (lf 131407411765419) (lf 131407411765419)) (node (lf 3359083) (lf 999907975236288582) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 100064886702108) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458380) (lf 1117002666804314140) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 8412697198885266473044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 7453277321781414592534) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 900819990360948790) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 1080987063388209196) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 130854232694894) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 972888580924456992) (lf 3195157) (lf 3195157))) (node (node (lf 1261025489527685140) (lf 1117015860944044039) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 1053967664244621364) (lf 1613893) (lf 1613893)) (node (lf 13134604255219358924836) (lf 8191246156226359771144) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3350935) (lf 909823887121399856) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1053952271081603096) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 1035937872303685690) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110621361578709332299202606) (lf 909804097522712588) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3539315))) (node (node (node (lf 13490004101) (lf 100064886702124) (lf 13490004101) (lf 13490004101)) (node (lf 12819243183) (lf 1117018059967332380) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685304900) (lf 9150666041026793046100) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16712122552) (lf 8781559988681230073878) (lf 16712122552) (lf 16712122552))) (node (node (lf 11879456905) (lf 125351036928011) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 1144014369366392884) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 6493929528659879837704) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490077) (lf 909817290051633188) (lf 3490077) (lf 3490077))) (node (node (lf 981871590588432522) (lf 1117024658312331376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747322053) (lf 1080963973643714614) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 1071965575314260038) (lf 3178833) (lf 3178833))) (node (node (lf 56628540137507) (lf 1080987063388209176) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314784459) (lf 1035953265466703930) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017742) (lf 6272613642368306118676) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 1144039658134208536) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 1144040757645852730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372022478413690945710) (lf 828752501322055700) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 221195) (lf 112159246352428) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1080992560946429980) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 9371954915616207143002) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438225983) (lf 6493974574551758274586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 131948912001035) (lf 1812111379) (lf 1812111379)) (node (lf 34638576148527) (lf 126450682773556) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321375) (lf 972859992011096072) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 90166933454884) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 100059182235672) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377247941) (lf 8265042165009354391606) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391829) (lf 14497022032) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 109960223064088) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 100059182432284) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 8855419050058031251528) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 101165002719252) (lf 958563) (lf 958563))) (node (node (lf 79174300680324) (lf 109960491499572) (lf 79174300680324) (lf 79174300680324)) (node (lf 3691421747) (lf 1080963973643681836) (lf 3691421747) (lf 3691421747)) (node (lf 14967005335) (lf 8855491120846208843872) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 1117002668079775816) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 1026932871938015284) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 747672310303211528) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375405) (lf 8781559997477323096102) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 109955995041816) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106405347334) (lf 8265123229802647207990) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642313) (lf 828747003226963980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 8781560010671462629438) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 131950455947288) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 1144014369366392860) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412365) (lf 9150666034429723279432) (lf 53331750412365) (lf 53331750412365)) (node (lf 991349) (lf 7305604289999667413014) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 131950724382772) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 1035940071326973996) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 101164465954828) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326217) (lf 101165807829024) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 1026940570868416602) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6644359235) (lf 1053962166686400564) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 909820590197129258) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 1144014369366392856) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 8855473083357955145782) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207784521898) (lf 909828289194442764) (lf 129207784521898) (lf 129207784521898)) (node (lf 3285391) (lf 999910174259544138) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 116553869918219) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 1080980466318344220) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 8634085149367948017748) (lf 5704933443) (lf 5704933443)) (node (lf 2089207) (lf 7453340372176197894166) (lf 2089207) (lf 2089207))) (node (node (lf 5435957261) (lf 981884783653765174) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1117024657037197356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 5460866824533992112136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293463) (lf 118757994070048) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1080989262411497483) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 1080990361923141684) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 8191264170624869285896) (lf 125909249589412) (lf 125909249589412)) (node (lf 3227973) (lf 118759067811888) (lf 3227973) (lf 3227973))) (node (node (lf 29140078338083) (lf 1144026463994478616) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829040083011) (lf 1117004865827602490) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192090799) (lf 7453160227091591118868) (lf 132507192090799) (lf 132507192090799)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 100064886702087) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 1117021358502264856) (lf 12282355879) (lf 12282355879)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 7010510426915794632724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 128652189450284) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 109955995041836) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761551708308) (lf 8634112174264247173210) (lf 118761551708308) (lf 118761551708308)) (node (lf 1720444884026638398) (lf 972865490777276442) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10403094675) (lf 136347495383051) (lf 10403094675) (lf 10403094675)) (node (lf 11732412989545260630046) (lf 918844280247222324) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17114587355) (lf 693629114774667272) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 7453277330577507614758) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 131948911755288) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 8855337975369133785142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 7305577262904345001996) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 14497022056) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 116557292929048) (lf 1597587) (lf 1597587)) (node (lf 101166882275492) (lf 125351036878876) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7453376399873705295892) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 116557561364532) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 123151745237036) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060294) (lf 9371981942711529554020) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3326211) (lf 909811792493494298) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 981901273039798283) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308705) (lf 1117004865827602484) (lf 12819308705) (lf 12819308705)) (node (lf 123709958062240) (lf 7453250292487068925960) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178801) (lf 8781442906086034505770) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 126450682724376) (lf 12819095707) (lf 12819095707)) (node (lf 15503794375) (lf 9150566945342316298294) (lf 15503794375) (lf 15503794375)) (node (lf 1630363545429098570) (lf 6272613637970259607564) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 118760409792580) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 136348770959384) (lf 13221568645) (lf 13221568645)) (node (lf 128654538793098) (lf 131948912001052) (lf 128654538793098) (lf 128654538793098)) (node (lf 62128917192783) (lf 9150539935839179931724) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 7453205264187376533526) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 136348770959412) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 981901273039798316) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 909815093511405600) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 7453367399271520305184) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 1117012562409111563) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 1026943867054456884) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 7453367386077380771848) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 101166881570864) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 125351036928024) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125765) (lf 9372026953419035902006) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574827) (lf 7231979437793722482700) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441009) (lf 130856380121168) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122313) (lf 128652189450268) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 1117012562409111580) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 891795194960723990) (lf 2023607) (lf 2023607))) (node (node (lf 3288604689) (lf 1026920777309929483) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 981884780365135924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 828743704423596040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 7453277329477995986980) (lf 3162395) (lf 3162395))) (node (node (lf 85231410240267290920763402) (lf 1144039658134208523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 1117021358502264884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 999873890375827464) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 909834889216999492) (lf 3293511) (lf 3293511))) (node (node (lf 55528357404677) (lf 1080980466318344216) (lf 55528357404677) (lf 55528357404677)) (node (lf 99739700883462732043010058) (lf 1117012562409111610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485287) (lf 6051225691885624573972) (lf 140203773485287) (lf 140203773485287)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060057112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1144050653250650136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 8486457146985404858440) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792661942320) (lf 8781415872393642328084) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 42333143965709) (lf 136347495268363) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369155862660497424) (lf 123151745187884) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14967054547) (lf 9150639022727563657306) (lf 14967054547) (lf 14967054547)) (node (lf 140203773386943) (lf 828755800259641370) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013723795) (lf 981894679258415176) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 1026930672914726964) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 7305631303900850290696) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 972881984257245222) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 3892674584) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 8486421108292781178934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 8191020978444014092300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 7453367415764194721854) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 119856096296984) (lf 872488965) (lf 872488965)) (node (lf 101166882259080) (lf 136347495333916) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449862223) (lf 9150611991234194735176) (lf 7449862223) (lf 7449862223)) (node (lf 13651122103079349665842) (lf 972888580119150612) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647179) (lf 123154362794036) (lf 647179) (lf 647179)) (node (lf 1387137825643986964) (lf 954873077803057196) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568620961942) (lf 9150666050922397696102) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3514795) (lf 84669375315994) (lf 3514795) (lf 3514795))) (node (node (lf 116558232961156) (lf 1053958868151468043) (lf 116558232961156) (lf 116558232961156)) (node (lf 1450145) (lf 1035944469373550644) (lf 1450145) (lf 1450145)) (node (lf 7181475939) (lf 7453277314084833198088) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 1071957877793341482) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 139646432870424) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 7453223273088327909388) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408231) (lf 972888583474593862) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 9060122652) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1035937872303685660) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 8855464088253328293964) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800679) (lf 7453232285785140805654) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 900819985864507399) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 1035947767908483116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 909823889604427824) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 972886381901168672) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 1117015860944044084) (lf 14161633475) (lf 14161633475)) (node (lf 13134604255219359170628) (lf 7453376393276635529224) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244351) (lf 7453376415266868084784) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 981894675969933336) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303684) (lf 981894675969933370) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826438324327) (lf 909804095912099852) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 136348770959388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 1035953265466703900) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 8855473099850629562452) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 972888580253368342) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1053942375476805684) (lf 16711622839) (lf 16711622839)) (node (lf 12913153249393756454942) (lf 972858892499451912) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 855774094523088932) (lf 3293467) (lf 3293467))) (node (node (lf 120407194820755) (lf 1117021358502264843) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 1144050653250650164) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 999873891047030792) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 108863999836230) (lf 3342667) (lf 3342667))) (node (node (lf 15369281669) (lf 1117012562409111576) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 1080987063388209210) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485231) (lf 7453178241490100633620) (lf 140203773485231) (lf 140203773485231)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 100064618266648) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 116553870049308) (lf 12416589991) (lf 12416589991)) (node (lf 112713499443340) (lf 8265123239698251857992) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186096) (lf 891813891221798932) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000833945388945089052676) (lf 100064886702132) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1974449) (lf 900819985864507436) (lf 1974449) (lf 1974449)) (node (lf 14967054487) (lf 9372063002007264231514) (lf 14967054487) (lf 14967054487)) (node (lf 1148553160883421374) (lf 7453277323980437848090) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7748434236364146507923) (lf 1026930675532202056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 1117002666804314164) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 720650714149552136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 909818389563260966) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 136347495268376) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 8265096208204882935862) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375457) (lf 909831583702794302) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409392645) (lf 125353654517784) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 981884780365135900) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 9150620998433449492552) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 118757188567060) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 126450682724363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461588500) (lf 1080973869248479276) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885013) (lf 9372063010803357253738) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 7453250305681208459296) (lf 3211529) (lf 3211529))) (node (node (lf 14228299908) (lf 1117009265149542484) (lf 14228299908) (lf 14228299908)) (node (lf 4765294659) (lf 1144030862041055284) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 101164197216264) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 8781541985277836836906) (lf 3506485) (lf 3506485))) (node (node (lf 10625473221738958618640) (lf 1026920777309929496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 57729796874311) (lf 8855464076158700388406) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 8781415867995595816972) (lf 129207851638955) (lf 129207851638955)) (node (lf 3391851) (lf 108858631127110) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 9328607260) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 1117004865827602460) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 9150566961834990714964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 909828289865531414) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 918834388870463542) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 1117015860944044076) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 909831586185822270) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8191264183819008819232) (lf 3162391) (lf 3162391))) (node (node (lf 1261025489527668744) (lf 1117015861950873696) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734412128323) (lf 1080989262411497524) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 891787499989942280) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 972888581998198832) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1080973869248479256) (lf 12013887651) (lf 12013887651)) (node (lf 118760746303624) (lf 1080973869248479290) (lf 118760746303624) (lf 118760746303624)) (node (lf 110621361574202983892762670) (lf 76972793921548) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3252619))) (node (node (node (lf 13490069641) (lf 3892674571) (lf 13490069641) (lf 13490069641)) (node (lf 16040468655) (lf 1144039658134208540) (lf 16040468655) (lf 16040468655)) (node (lf 1531287650685304852) (lf 9372026969911710318676) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905708208312) (lf 82470352060438) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 11879587985) (lf 125353654517818) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814629418) (lf 109955995090996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 972888581192892452) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 1144050653854679160) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 1116992771199549494) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211601) (lf 111063023091786) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 1117015860944044056) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1080989262411497530) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762366017710) (lf 828750302298767380) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1117021358502264890) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7453223277486374420500) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 112159514787884) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 1117021358502264860) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 8855464095949909688410) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 828750302701420570) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 131950724382778) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148511) (lf 128649974464564) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862863) (lf 675614717875765256) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293473) (lf 118758262505508) (lf 3293473) (lf 3293473))) (node (node (lf 1279039888305635340) (lf 3892543512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 8412616117599299239990) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 828743704692031500) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424597) (lf 122058139484240) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 109960491499544) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 109955995041820) (lf 12416491657) (lf 12416491657)) (node (lf 6376005711) (lf 9150566955237920948296) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 1071957876316946452) (lf 958547) (lf 958547))) (node (node (lf 918813498284261508) (lf 112159514787892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 1116992771199516716) (lf 3959857203) (lf 3959857203)) (node (lf 14966907031) (lf 9150666047623862812768) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 1117004866834595916) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564849) (lf 1035940071326974004) (lf 1564849) (lf 1564849)) (node (lf 15101313240) (lf 747672311913824264) (lf 15101313240) (lf 15101313240)) (node (lf 3440941) (lf 91266445082662) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 112155286732824) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 8412697182392592056374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282160193960349040712) (lf 7305604284502109274124) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 118760007335998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 131950724382744) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 109955995090972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 9372026963314640552008) (lf 62127843434573) (lf 62127843434573)) (node (lf 958565) (lf 7453178242589612261398) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 136347495333895) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 1080976068271767596) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 909804098395127820) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 1071957877122252832) (lf 3178765) (lf 3178765))) (node (node (lf 10256524826167014998022) (lf 1026940571136852058) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97322144410151951708749891) (lf 1080983764853276724) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15504007331) (lf 7453340364479616499720) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 8781559999676346351658) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 109955995090968) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 9371981917422762115126) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071985919098699946) (lf 101164465651724) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3309935) (lf 999917878088810570) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 116557561364508) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 1117009263874179100) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 8855446078252865290324) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 7305793441184017317910) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 1008906381149601846) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1144050653250650156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 7305541231908302716936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 7453232293481722200100) (lf 3326231) (lf 3326231))) (node (node (lf 32437673615379) (lf 1080989264223535204) (lf 32437673615379) (lf 32437673615379)) (node (lf 55531042086981) (lf 1117019159478976564) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369535652) (lf 909801898499457032) (lf 15369535652) (lf 15369535652)) (node (lf 3162439) (lf 1071975470382039088) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404707) (lf 1008922871206674456) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979623499) (lf 1008922871206674490) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735783) (lf 675621313334919188) (lf 140203907735783) (lf 140203907735783)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 100064618266635) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1144042956669141016) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 7453232284685629177876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1400971) (lf 131950724382764) (lf 1400971) (lf 1400971)) (node (lf 1369121227842879504) (lf 112155286732844) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 972894631594852500) (lf 8855473103149164445786) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310388959) (lf 828752501724708890) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013707411) (lf 136348770959418) (lf 12013707411) (lf 12013707411)) (node (lf 11732696719070832476190) (lf 954873077803057204) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14967070879) (lf 693629116385280008) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 136347495137304) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 9150485880549023481910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 7453151215494289850380) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 130856380727406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 116553869885451) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 126450682724380) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 8486529204579442917448) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 891794095449096212) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 119855827861556) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 131948912001068) (lf 12282388643) (lf 12282388643)) (node (lf 999917878626533526) (lf 9150666049822886068324) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3416479) (lf 972888580521803802) (lf 3416479) (lf 3416479))) (node (node (lf 83417800140907063963435012) (lf 1008922873824018516) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243169) (lf 1144026463994478644) (lf 12819243169) (lf 12819243169)) (node (lf 15101264032) (lf 765686708812726280) (lf 15101264032) (lf 15101264032)) (node (lf 3211569) (lf 909828291207708714) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 128649974415384) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 9371927874227233570870) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098538) (lf 7305631306099873546252) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 107759119499332) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 139647037456408) (lf 10000375941) (lf 10000375941)) (node (lf 128654337392778) (lf 136347495383068) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523817079) (lf 720658409120333846) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 139647037456436) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1008922871206674476) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 909817292534661156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 882793494874718240) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 1117012563684425818) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 882780299124572168) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 101166881767472) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 126450682773528) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 9372062982216054931510) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 7453340366678639755276) (lf 69826572574823) (lf 69826572574823)) (node (lf 3457393) (lf 130856380121192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13745036271621) (lf 131950724382748) (lf 13745036271621) (lf 13745036271621)) (node (lf 7449468971) (lf 1026943867054456860) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 8855464092651374805076) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 972886381230080022) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 7305577260705321746440) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 909828290805055524) (lf 3195163) (lf 3195163))) (node (node (lf 85232590831888008332066826) (lf 1080990363735162982) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681115943860034904068) (lf 1144042956669141044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 74773770665992) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 107764488208452) (lf 3342663) (lf 3342663))) (node (node (lf 10773348923200854310916) (lf 1117009263874179096) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 1144034160575987770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 6272586620770541846548) (lf 131407411994831) (lf 131407411994831)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 9328492568) (lf 1106053) (lf 1106053)) (node (lf 11879637157) (lf 3490021404) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920055308) (lf 8634031099575349706824) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792259289136) (lf 828759098391920660) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 42333143932933) (lf 136348770959404) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450159) (lf 126450682724396) (lf 1450159) (lf 1450159)) (node (lf 14564352199) (lf 9371999951612480929882) (lf 14564352199) (lf 14564352199)) (node (lf 140204243271902) (lf 7010528444612839030810) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161207443) (lf 1008916276754251848) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 1035937872303685684) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 7453205256490795139080) (lf 17114587295) (lf 17114587295)) (node (lf 3326247) (lf 7453376409769309945894) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 109955994976280) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 666609717644263436) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 7453376422963449479230) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 123154362794008) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 139646432870428) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9371972920119112007752) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 8191264177221939052564) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 125351036878859) (lf 385055) (lf 385055)) (node (lf 1387172460461703204) (lf 981894675969933356) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1108007568218308758) (lf 9372026979807314968678) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 118757591416858) (lf 3547567) (lf 3547567))) (node (node (lf 14228299922) (lf 1080980468130512980) (lf 14228299922) (lf 14228299922)) (node (lf 12416589985) (lf 1053958868151468084) (lf 12416589985) (lf 12416589985)) (node (lf 7181492323) (lf 792708308187611144) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7453340383171314171946) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 100059450884120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 9150593966940080570422) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 7453232280287582666764) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309929) (lf 8191264204709729747014) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 3489890315) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 1053952271081603100) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 9150611993433217990732) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 7453250300183650320406) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 1117012562409111596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 111063023394890) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 891800694129475616) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1035951068658057312) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 1144037459110920244) (lf 15235375299) (lf 15235375299)) (node (lf 13134604255219359170596) (lf 891787498379329544) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3277119) (lf 891809488611885104) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1026930672914726936) (lf 12013838499) (lf 12013838499)) (node (lf 972888033719779464) (lf 1008916274136809530) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110620845065368920025317422) (lf 972888579582279692) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424627))) (node (node (node (lf 9740205143287027277830) (lf 9060122668) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702699) (lf 1053967664244621340) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 9371981933915436531796) (lf 1728659) (lf 1728659)) (node (lf 206716307144808) (lf 8191264178321450680342) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456909) (lf 116553870163979) (lf 11879456909) (lf 11879456909)) (node (lf 2039993) (lf 1080963973643681844) (lf 2039993) (lf 2039993)) (node (lf 105785658228184424664121374) (lf 666607518621007880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391773) (lf 7453367401470543560740) (lf 3391773) (lf 3391773))) (node (node (lf 86871821664394) (lf 1117021359777448042) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 900819985864540214) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1071931485487693832) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457357) (lf 118760544862278) (lf 3457357) (lf 3457357))) (node (node (lf 125355399856260) (lf 1144034160575987736) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 1117015860944044090) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773452495) (lf 6051252713483388846100) (lf 140203773452495) (lf 140203773452495)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 100064886702104) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 119852807585820) (lf 11879637129) (lf 11879637129)) (node (lf 13758922892) (lf 8412697192288196706376) (lf 13758922892) (lf 13758922892)) (node (lf 16175186096) (lf 909828289731313684) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017446539126980612) (lf 3892740107) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 918834384642424876) (lf 16174686353) (lf 16174686353)) (node (lf 14564253847) (lf 8486529217773582450784) (lf 14564253847) (lf 14564253847)) (node (lf 3162371) (lf 909828290133966874) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1035937874786959432) (lf 1220629) (lf 1220629)) (node (lf 140200551833775) (lf 1144024264971190324) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818512) (lf 7453223270889304653832) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260715) (lf 972888581327110182) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 139646432804888) (lf 6375596055) (lf 6375596055)) (node (lf 56630151012419) (lf 8412670160794827784246) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 5903651734897633214476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408225) (lf 972888582937722942) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 126452897726488) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 1026920777309929500) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714439) (lf 9371981927318366765128) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 81370840432660) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 126453166161972) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1117002666804314156) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 9372063014101892137072) (lf 15101272265) (lf 15101272265)) (node (lf 3227913) (lf 972870988738150432) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1144030862041055243) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1008926169741606964) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 118759604944904) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 909820588586516522) (lf 3522869) (lf 3522869))) (node (node (lf 87046200935750735069642768) (lf 1035927976698888216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857656139978) (lf 828759097855049740) (lf 130857656139978) (lf 130857656139978)) (node (lf 3441003) (lf 118760544206918) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 109960223064092) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1008922871206674460) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298454544) (lf 9371927890719907987540) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040055) (lf 101165136740374) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 1117018059967332396) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 111058526797898) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211543) (lf 909815092638990368) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 1117018059967332404) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369781444) (lf 8781541966586139164680) (lf 15369781444) (lf 15369781444)) (node (lf 3457347) (lf 8191264192615101841456) (lf 3457347) (lf 3457347))) (node (node (lf 15235113123) (lf 1117002666804314136) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 118756651892748) (lf 132507192090855) (lf 132507192090855)) (lf 3375481))) (node (node (node (lf 900799099506311300) (lf 9328607276) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1080990361923141660) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 8412724223781565628506) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16711876792) (lf 118757322981398) (lf 16711876792) (lf 16711876792))) (node (node (lf 792721505079361672) (lf 126450682773515) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1414164371814629402) (lf 116553870164020) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862875) (lf 7305586267904576503816) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 8191264186018032074788) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 1144050654123114616) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 7527172402059630149686) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244369) (lf 118760813297738) (lf 3244369) (lf 3244369))) (node (node (lf 10846928735012479320070) (lf 1035953265466703896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 1117018059967332410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 7453205263087864905748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27910 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140384205840a02f289fc26b20c51dce3f78772a27b023c13b80daa277017405e86cf0fda1aec03a800520cd1da605e86cf0da61fb43ee86bb0ed201cc00383a0a26b02f436786d30fda1f7435d8769226a0e8289cc2dd064510160488404a26f01a413c80daa26306640429130a26b001c03a5133858a41d2898c107058a431a897c247001e05b204fc035013d44b6865871ca25703a42159118a24f108c02e8341224d44a602e9127877e0e8a892c0e9086215bc88c51238ef6117236cc6d90179448638e87dd223f1b8488d511d817a1b3c3f686bb00e9446e02e8157028d400e28e9002a2330f04857c05d215d445e17d8ff6a22b0afc86351138d9e02f282fd05f0529419e83382008fab1fd43ea86348e2b1c543cc86e50295444602a8132a2130174884510f85f20c32886d0cb0e61442e35d87ed0dba051a03bc05d00ed442601c8070a20f055c073826520e9441602e905ca14f147422f507580ba42743cc871503fe003c0029074a13b017436186e5214d081684e82048eaf1f143ab5103820e065c04382f9058a05b487a9101a1421bc283fc015017a41fc35150ff8f321c8287dc199010a43ea3b2c7dd0ec943f608590d88edf1d6c3b750fb861a05b487cc7590f321bd287bc6d10179420617c80bd210205b2801c0bd08be400c36750cda19a06f287ac107028909060438240a1d7191487550f390061d1e3fa8746a1e31f1438f50ef813643b639087990d9941f604580f7217519ce33987f38d021f843fa87f2838341f40e046758c8a118c33a46b58d6a1e22875c64f0ce543a6850871c8fc71f943f146d78dae02f23c2c7f50f09407e15382b88e331c6480f828ea1cf074485bd0b720c5439615382b78c960ada871c1ad06453f567ea8680a1c316547f750df855a0c2417f50dd81ea425286dc0f30d55416e06180c920b5436603381b105a6054286bc0bd20fe1c6a86ac7ed0e31434e0ab8070a1a307442b98206a19f1f7438850cd8e06432e3ee86bea183018486050c982ae06f2863c05f218d1d164008744a18f02f436986a78d4e1b840a550c58e36428c14850c38092406a860c03700e11b263f786c89fef18d43408ff70fa542fe3ff868a9fff19147ff506f8c6a41bc3d450bda022155a85dc051014942e6043806103a242ac85bc2430e1e42d63f7871aa13b427438850b380c242aa84bc0bd013a1b3c3f686c68d57022c02380a48d431c3438a86a10d561aec3b69096a1631b4c05e50af817a1b3c36986a10d4e1aec3b49097a12e01d2856c7dd0ed142ae0e88200a1530d041d350a780e2000c0a25099a13202f2852c09b051e1b24851c7ef0e5d427e84f80bca137426c05e50a18fba1b8284fc6e1213b1f74369509b8daa405c0a250998dae0a4c399c6ab0e65425e00383a2a12b022c82d50938fda1b7283dc05f20f5424602f803901ce055c82ec071017a417435d508f8f8a1bca838d0710e1942360cb8144a1170a1417550898fda1c32843c7ef0ddd1d9e3f68766a10b02f436986a70ed20e82841c0bd21031bbc83fc7ef0da141f605e905d0dfd05e60468178a0f7041c83cc0bd0da61a9c3708146a0ef042c0a846e38dc61f143895075828a01c4839c6dd20e31fb435d46db8fde1b6a837c8010fa541960479064a01b0244806506d8d561c52835c5350b5a1ae635c87baa0d3200c3dec7f50f79419e38a80bd0d561b5a832c281049905ee046817aa0c707440ff417b822605ea830c28f017a417e396905d8fda1b3a82dc04f01491f3e30986b38d661f3a82cc64f0d123f7c33850578422162282ac7ff0d11414e046817a9fc7193c7f150518bce1a623a1c37b09151ade35b8742a07b40f43a2467d897a19f2827d0430a3d413622a851e856b047c0f182b48ceb11f43c486750d6b1ad43f4504b837614827ffc7ff1ffd4126328859d0ce1411e0b281849fff193c34546af8d5e1fcc7ff47378fea1cda3fbc7f71ffd411633086788fff1ffc35cc6b90fe31fc43405043a0761e7a820c1d900611e1e32b868a8d631e1c358903f8fee1a0281ec8010e69403e15c87398d02403c39c503b8d5e1fcc34050398c8a19d23ebc7d70c6940de3f28786a06b046c08c86428dd71ad4375478d90021e322a6c54d0c851be637c90338fca1ce214cc2a10532036a2a6c02b005a1532818c281049140be13f824aa05b0e1420c436b88c611a41b580150ec21fb434f502b83aa0922814c4a709460472813c10f026512d61a884b4a04b024421b83510809408e0858132a04335ac1de8d58a03f1fb439647518fda1d4280ec06b0cd20eca80dc06501f201fa80cc76b202f1f143715015819a034c01850138c8e156c808c6810f5a403e3f287f683b3075c0ec8642a01b10e4202500b8cbe19e2804c44101b5401e31b863d0961401607c806507a601fa801c7ed0ef5400613e8602896b024421b83fe895f12d431c84ae9fab1fdc35887390fe61abc3f08fd49fff19143404ffd87ce3fee2698ff98d021e347fbc8010fe13fd6141824c9fe7076c1244ff187ce16c27f7c6450ce6155c7f6c7e10f571fd43d54feb84b23fa634087290fa21fe27f3c3e709b13f962c18fd29fc719cc7f0c6891fbf1f7c7eec8010ffd3f6e3228fd98ca619d27ebc46f08e200c27eac6750c5a0ada7e9c1db04fe0852338c6450ce13f46228845518a1) (q (ReplayFast.packedGroup 6 0x1b4405e84311e2e127c78f517b82b205f437781bca2f345d4149517781d243028bac1a500ce054400d915581ea0292355c01b014b022c05242018526080474e8f0d1e5602140cc82f904e2074412387210f321bd43558dc121a6447c76080e102fe453412a8eed044e3d2a88fc067034a0542869c0850202042c0b681811c311aae7958271010a074417c82470e361fbc368871d0fba1c440cc86ab1d8201848558f610ade3d547ad80ef017a109c2538f5e84030a4c13390d3223e3a640cc820121b63cbc6dd8e99010a01840339175021605440d982271e863ba48b09154a2eb36ec709803d1d7a3a640bf80ed010a429412b82271dd145862138f3e9e73130c805420183320214133806701f206940a8801b0202042c03f86ab1b763cbc709803d01c6089c7748f45039a095c030828f20c21cc43ee86a50e161c4400a81ef04020e7c2a98f3b079e3ce28a2c0610e3a458438d511f84ce021c0e8911f21b645146d48e8b04a645ce121871b0fde1cbc897514583a2099c8a28dc51d8645c6071825302fe45328b7c2531b8945b6080810b21de45a68b4817f02fa363a8b4cdb1030237fa8a2c1d1228a094c1289167844e36d28a2c267010e0be4123871b0fde1cbc8978db101c645340c09145009237fa8a6c08705f2091c39087990d9a43bc001809aa25f099c89751459b6206048118dfea2833b0c0be8e1ea25f03b4147511f83a2021c1338067034a0544080810b0d56447c6d480e32243094c38cc7190485447e0e8826721de0ccc6e281811c3d442e12982511b6943be043819905f245b40b650d384ce3c2474982f921a63aec07682f904ce43bc78747018a3a3c82377c0870e0a1c043e287ef0e3e1bbc89750ef810e089c77381cf04a2459a851d0a30e35434e0438067034a05440858e0f0d5636dc0718253007a0604369d0ef04891aae07c86aa85270a4c3698f131ea63a948698f369cf339e47d150f584a2089c77950d3810a1c5285bcef3044e3da238acf690e2a03c47ce4e798ade3e5a38ac1d104ca089c7798fa304a2090c38d87ef1f3a1cbc30782908da71b4c74e8f0d1e56396c042819905f2041c030827103a20b148bb46d384ce436c38a86d304ce021c0e890b71c8e367417c82470e3a1c6c3ee87ef0e161c443978e5d04a6038c0e88061044e394c01f90ab052207bc2c98e78a16f0b140e8808700c2099c8698da904a642da869c2c503a2021c030826705f245d238ac2671e123a4c6db808705f2038c129871904891b4e74c8e5703320b14797810700c21c540308227229a3ba22e9c19900c20b1487a42938526174c7898f531d4a351c73286d302ae055476490dd1c551b4e0838197010a434c71590dd0da63b2236ec107032e1aec3f686dd2235434e083819701d2018488590c08da7055c074826500c23e7473d8fa1223e1f7436980bd084a3e5c24d8f9e827700bc01681f7205a04ea73dd1510a3a1b3c3f686ff03851bce042916e8ba70a4c2e98f0d1e12348c7498e55010e0be40cc81070de605cc73d8ebb02ae4484074805d010e099c12380051e3a01c479186bf0c1e1f7439882949cf7021c13380f52176434c73d8f20a1a71c6c3f787530da245a285dc0870116091c0e790bb1dcd1bce074805d05f2021c13386f10de61f743e286bf0e3e091c002914121a63aea8a0c05d21ba451470746a7820e0664074805d05f2021c13386a702e61b84790914102ae3aec07a8e7aa2830664074805d05f2099c87a86dd0fda1aec02e8087213a1e643909141048d39ee2928f1e8dc3431c0a584f30dca1d6418946a780ba1bc43ee86e121ea055c0aa8ebb21ba383a2e9c2930116018413886a7058a391c72d8d011cae02140cc80e905f20744123871d0e361f743f787110da21cbc3a98201017a15a42108295061e0a3c30385d30d06094473d8e530c06014406280a4a1cf013c09946a784e245cc6858e9d1c8e03a40ce910720ea3a2c0aa90dd1be914960d4852503910a4e8b886a721ce3c347848d231d2636dc133808705f20174074819904a6091438d87210fde1e64368872f0d9a02f404f82670526111c78e516981d2017413380bd09e60c3a873c2c522d2391a353d17121ce45c4042819922e63c347848d231caa36dc13382f900ba041c12986a7048945ce0cc808500c209c48b98f2b1cb60be40e8810722ef091c353c6a70e3945ce1388061010a45cc17c81d122eb091c38e87dd0e22418a8b9c1991cae34b48838ebd06663cba8b8cf131ea63a9479b8d471cca373c0308265010a07440748197006a094c121871d0e361f743f786bf0da21cbc03a80bd0522112c7ce50e79d263a746d48e9900c209c4041825321cd45be0b9916da1e2091a8b5c47309c943c687886f2a2d3021413882c51cb6340472b8d9d01d20be40e8825322cf1c64123510fa13a1d663cc87588eab09c40308199221e418c38887dd0ea9459678782c51cb91dd63ad8774a2c71fb437651618fba1fbc38587110e5e07bc100915f8b260a428aec10302a605128adc1a501b545661d684b2a1af435c1234ff5811e3fd282fc0bd0c1a417a8abc4d11fed455612b80e320c1454e0308200a2a303c421380bc8dab1b5405e510380c2440a8a7c061058a08128a6c1cd03fd452e14b80daa29314942595147868242128a2c15500e1450e3b386baa283) (ReplayFast.packedGroup 6 0x44aa400c26522491a8603186a08ffb064484847fb84da43ba3fcc427214d1fd613382948fdf09c489847ed80c643423f2c42d21511f760c8915c8fb7064488d47d78322441a3e8c42522511f2613590b88f8f015409e407580ba01d2038c05d00e101ce02e80728ab3191c2ac416d810a05b20ffc06103fd090e043824282df02140b74173810a05ca1d1c0630745026e041809a87df02241f743a180c60e821d3c063074d0e9603183a482e302140b8420380c2080a103c061040d052e02f814a828f017c0a3414980be05220a2c05f02890fb604483ec87e302241f8409d81060272050c08301411f1622984108577192c15d42b98c960ae215ec64b05791206324848088ff192423f447d8c9211f2123c087048d0fce04483f28cef191433b447b8c9211ea122c0870489156e323855a8aab191c2aa45578c8e155a3d6c7e50fad1ba63f286e88f4f1f943d646f78fea1bda352c7dd0d491c2e3ee870a8ebb1fb4889469f8fda1a7a3a7c75d0e9d1cfe3ae873e8e571d7439546fd8eba1bf23d2c7a70f491e4e3d387928f131e9c3c447798f4e1de237dc7a70df50d1e3e883468f831f443e047778fa21dda3b8c7d10ee11ebe3e887ae8d5b200435647bb90021eea3adc75b0f911ee63ad87b88f371d6c3cd47838eb61e0a3ccc7990f8d1ede3cc87b68f2f1f143cb47058f8a1c12351c7ef0d451d8e3f787628e131fbc38446818ffa1a023ecc7fb0d011f4e3fc86808c6b1f6c31a475f8fb218d2356c7d30c690d1e3af8346802b1ab400a46a98d520052352c6a500291a8e35180148d3f1a7c00a444381ce0174221472185f20664136830c8e3701740c780e902b200dc0be84428e2b018489f4711820e017c846470d831e45fa37ac64b203d19f632f867c8ddb023c81746d3811e40c2368c055204d1afe047902a87ff02441ff40ab811602aa201c0691fc91006048840087670244201421580d20852124c08f0491092e047824a849b023c1264359811e3fca127c08f049d0a4e03583b282a3019c0a8407f80ca01fa053c08b014d02a604580a882ef02340bb4201809a401205ec0691fa5027e149809f1e263d4c1008ec91d4a063c79b808519ba1afc6a385d11c56042c076806702a206cc7d080bd04a23bcc1ac8f9e817b0744132806104861c6c3f786d1017a10c436945d181da063c0e8808504ca0184082815902fa00dc86086bb0fda1a7c376870d002a17448bf46bf9ea608047648ea5031e3cdc0e8808504ca018438882010e2a019c0a881151d923cdc7a986f51d4a063c0e8808504ca018412190b90e361fbc36886bf1f4240a473c471580ce3d4c7648ea5031e3cdc0e8808504ca018408581510e2306cc7d086bf0da21fbc38d82430deb43d47b446d39f3e1b3e24f8f968d7f45447ce42019eaa38ac75282011a8e3d4c79b86bf03363e8424e8f9e8d7f00dc074810503a2021413280611f3e127c24e8f9707363e822e8c16f2156418c29c846705f619647fb4201810a3cdc38a8f52813f0a4c10085d1013e3a7469a8f0d1e563704042819904e20be40e880df048e1c843cc86f521a6447c760817f22fe453470c82551dda0d647ae409f84ce1b3c04f8e931b523a64745808304a607448b9409f84ce02140cc86d3013e34b46dd8ebd01d200d40bf9179214a384c12b8ee91e820d6602a810b00ce0544064849f0932128409c81d9091207dc018853f06b1110e8668070813f01840cc808504ce019c17c81d122da091c0a8871d0e361c840d987dd0fde1e6435f86d10d9a38ec07480bd013e1c446eb409f81d201840428dd7006a094c0bf8075013e110c76c4dd79bb210c46eb849f1ba538ee1338d1722e233a2388c25322991b4e04282671e12348c75d8db705f203a40bf803504a61b4a367c7111c750e6e21880bd20ce1b3c36887ed0fde1aec351807507360052388c267010e1c447498d0b1b52074407491208e233d540d2826700ce066417c8f5f02a2099c04382f903a2091c38d87ef0da21c743ee87110d7e1a940308199005a0404877907701d202f485584210ad245d40c08037002a01d41cf83b50766374a8bac5690842363c01a801500ea0e7c1da83b31c5941de678818119d13d7e0438db71c1e094c0828181048a43c40b64f55834a019c83b45d184020a4c2e88e9d1a6a3c34795808503320be402e827103a2091c38d87210fde1e6436886f522ea3b0407380bd22fe3864085806702a206cc7af84311eaa127c7ae517f810a04140be816c8ba3080414985d11c773a6471d8d2ca2fb1524018517981d205640be90cd218138ee0cc80851e12099c7a0849f093a3cec7a191251e891ca63e887288ba30804149917922fa17446858e8b0d5637d408590e68d57064c0748061010e099c0ac90c10d761afc3f687dd0d9e1c0c39880bd03860a542268eac8ba3019c35585d10216416c0a846ab84ce021c0e882f9048e1c6c3f786d10e3a1f7438886bf0d4a0664030810521de05f468b80e9006e02f4855801500ea10842b4833b07360ed41d98ed08ba3099c04381d105f2091c38d87ef0ea61cbc368871d0fba1c440cc806100ce33c407480bd21560a5418784210ad2181c2e886831c76180c06280d50d5605428bec08704ce019c6918e931d7603a40cc82f922f6383c0858151018606cc790917d0fde1c6c85d517d80ba))) (q (q (ReplayFast.packedGroup 6 0x14486c8e0702b2055c6f2444b84c6021c12880390486429438e90b5219643dc22580749c0f40c485c817d1c0d338667085d11c71423604f839b1fcb0cb47454efd8e5e3a4a73dc75d22451fe601581f68e33011c03f839b01da063c39781d104c6021c38c8dd9014e10641e790c48e33011c03f8f7d1efe10941e88f728383027c397839b0382436c833822e8e0f10842138425085235946aa8d69036a01ac84646ff828e44040b741bd831e1c7c38281bc8bb310a430686d70f3217620e0c0ed031e018413180870e3203cc6788d6102fa1bfc0a98d011ac6127c24e8d551aca10c428e81c08dff030c06280ed031e018413180870ff20c8c0de86ff0e0e1d7430684271ad21a546b247f9857e0b4c3718d008e0f098c38387238e660a5238cc1d104c61c64391824304a2436c73d472384c601840768087031e42d487b872319e235840a984271a02358c24e8d648e471c8c3c180ed008e01fc11383b5199a3f947038efb02a61fe47298efd093a3bfa666c0ed203d1c660e882630e32090c1288ccc9f071ce415b4ccd999a39ee73d8d1e9da3171429e854b03ed3336023807f014e089c20c83d31df91c66076818f0e3e1c1486d8cf102fa06f21cdc72f03a2021c7c180e9073643bc855439b9f0603a439781d104c6021c8778ccd073637fc38c825121e11c660e880870e311c46836871087370184082803702aa393476d849f093a3b4476e819b073533368778f8321ea3332883c33d1da143d681890f1a0ce3ae2770c16d21e2091a666d0ef1f0640c475c8051199a03a439781d100c2098c043809f1bfe04148bb80370d761af484490d50d3e1b6c0ff90b3048e14e415f865905f6434c0b080a50eba031406183231db210a42138ee10d2a3b72877cf83013e0cb40368232a1db10fc873c3490525434e09790d3026140c6074826304a240c285cc1d100c2098c04390b904a2381c667810522ee00dc35d86bd2112435434f86db03fe42cc1238539025e04c432c82fb21a7439423286ad0e6942e607481d104c640c41218e070e3a432c8bb4f838e5e0744043809f21723e0c6d8825301c61c627c1cf8301e2038c6ea4f83865a3df48b781d1214a183c7c150d19baa40ac77d50b98e5e42e468b90d101e23b62868cec303a2089c75c8edf04a242943078ed8a18b3e0c2b78f72a18315bc19e83a2a173027c35190b8a177199434b50b9865a08b2855cdb104a61c62854c289214f10fc06d50a584c643141215091a02e051a808d0110ab11c4621886d68dc71c543718710a11b0a2406d4fe59e02183c77d4cd18f1a13ac269472f9fca3aec04f872f1a463344787444d8386113414a4f23831e05f401b844299a3334470790fd1caa055c07686dd00ee3c741e48f22a0cf013c09e8133015600ac81681f6a0c71aec84987daa063073c01c8243225a01c2668c05d01da063c6688263010e05f40ac8105006e01c435d86bd0d82458c3ae86db0e0a05bc09881bf08c640be2758ffa8e5f3f94397502b807e073c813c09b21da090a397c72f1d75407e0438251203d1cbe0768f0f04c6089c7738f2304a2073c12190b50e5e0a443078f1ca03f073c38c5005869e0d343214ff380e241cc3884fe59e1e0cb404f4fd38cca140c34b4f5380e20bb635d82d9a126051a09dc70b0e39027e04f813b05b23a747958f5303a209b417c82bf05d920060c08e3a85b3027c16c82f11e5d1f1e3bc87d88ea70bc4122471ba142052a367c4b90f8d1aae389901702950b96085911085b304ec0e8826505b2027c15f82e51b52094c12183998e3a433c38a42e583a20994172824704860be41298dce85b304ec04f82bf05b21d4a1a9c1570e210b6686d813b013e0d4c74c8f371a5a02140cc83991d7a1c6c70982bf0fae395c02780e904ca022c0308f411e5e12747a186ab03fe073477482d91e7620047a246aba0da458436b439984ca03a43558f370332021415f90dd1c2604141cc81cd1dd21a8e028915487334374709803701d2099403081ff0e1e41b436186d700ea1a8c7a08399093e3cea355cf3703320afc72b907502aa384c87382b10cda0bba1a9c13b04ca436c030809f057e021c0e886cf0d56351c66e8ea51d9203a43eb818f0ba21c547328e2b0e1e41b485a86d704860944779804f01163e7c24e8fa108623e5c7b482d98216019c16c82cf0272121432181d906a600c2355c1d104ca0afc38a870f216a091c12182f904a2342c7458e910d561f5c6fa8e47021601440994f5f8cda0b9a367c1d1010e099403082bf1ebe351c75280e90e2a1c3c83690cf0d8643747158105006e45dc351807502aa39947cf86cf2162066c24e8fa08d9f0e643674f5f857e03d40e882650e2a1c3c85a824704860be41288f5d9d2239ee02880a49c7704143fd47539ea63a7479586a784da0be40e882ed848e0b9638e90cf03fd0916172863b05d904ee04f82bf1d263c4c7848f0d05f209b409d8db704a6091438f87570e41072e083814a82773a4c78981991e1209b417c8f0d013e0afc04590db1a4603a43538e5500ce39ec75d830d1c761d4c70790b5009e042c12381cb039e00c4773813b015539ee749819905f203d413690bb0e3e1d5c1864e7981e239ea370c1a10dc138ee0c7917a8e33098c38c413b803e04ea6ecc06120cd0816030820486d7119c1b54dd78112) (ReplayFast.packedGroup 6 0x1c7485085d31c9a45b4099444784d6074466f84471a8e0be44009103048e33c4680871d19aa3d52223c26b0ba242dc13581d105f21fec12381010e3a433c6658447223d337e049826b03a206043808d4720ee333617c824719be1c7a380cccd04d6074417c82470e3e1d5c19b87011c3d332e11491650e291c66070826b03a2021c03080410e321d443978ccb1a8e33a468b82f92206022c37782471a0206fc38f90b500ce423c87b8171084213ac6b281b3094e036c6aa827d086635a2665c0e100821cbc666826b03a2021c03082f92206091c38e90b5219e43dc69a8229216643142538cca9a6b08a472e4cdf8eae1c0266ad0cf088d333e7b481d10ff6041470f471980821d4438c90db04523712666c2291ed1332e1148f81084e3df2663c06722b51d4619a80408e8706640cb8e648e331c64674472f8332063c7644719a1b6029468b804f02fa33c2070c04101c20cac787470d8a661562383c03500e1038604d8d2301c236dc06f8f091d263c4c3868e931e12026c69180e11b6e037c01a804100e205fc75d81811c1e3c4c35d87510e030cdc39082bf1eaa4592070c04101ee022c04d8d231d263c243668ebb01ce1c1c3868f1304f6038401c907d1dcd0386073818f00ba021403886bb0d82432c8498705037e038471c8e5481c3019c0d880db084242c41378f2501c21c0478e471180ba40bc3ae470d8e161aec0388003000a1fea385c2f904da458c86a86dd001e091a383c0f702fa425470746dd85f206640b646cd80820cdc787409b81363c3a365c1b501c104ee0e78243027607ba354c4bb08d61d0a2f1c33d074111362f180da813708a4020c04101363d2a223c2bf0e29026e020809b1e5d110e01a817f08850e6e8a9801307450b66132856d0c16175a097c3470ebd03861449008814314f42e2409f8a86163204dc0411d3e0b640e882650136094c12190ff0d9a038c043806100820e6c0c7817f0dae02847be84472149026e0208e9f008237141cd818f01da021c16c826500c2010404f809b1a7603840ac81571efe387c72e81b10216054424e82bf093e3e0438a87111ee503860c780e101da39747be812f1efe01dc1df849f1ee504be076808704ca018422640e19efe063c076808704ca01847be86dd1cf201dc7c083bf09363dca04dc0f30e32010604f812f00823c3474e8f2b1b820cb4760818f01c21b2c69a86a9006a026c70c90fd0e1a396a04dc6a901351b2e6e08f0d04d63a74760817f01c217441138eec8ba30954815409b99aa0604082803501be0744042826b00c201c435d86bd2112435434f86db0e2a42cc12182470cb214e412a82fb21a50106097809f05b2099439780ed00823a646d481d104a6090c38e90cb013637d487e8e470ba2342c01a815700e117460768e9903a209946d482530486089c748803f228a3aca04dc0ed030600f466540418082026c6dd85d102b2055c70990fd1cad174601a817f031e110a0dec2a705f9026e13281d1013600d466f409b998e17446c790fd01da36740ab8ddb0dba01dc1e48dd4808303b40208dbb1a5a05fc113809b007e3ba204dc265044e3d1477481cd04ae026c36586cd0e16433c39981ef22be454a020c18f010a03b4132806103a206f47038041199a38b2020ce07006607440c7808501da06e4132806102a6333c6748cf11ac6094c02082431a9a42d424490f70272009407f87071ac1333e0e8818f010a03b41328061199b3334129817f0082090c85a90f701da094c0e88265048643fc36680a12056429422384110eee1f4c1138cce999b33348b34e2d99d2340401e90fd19e106f60e882651c5a03b4674825302fe06f41214e2d83a203b4132822722164294716817f205643443078f009c5b37546da8251214a183c6ed4e0783a203b41328cdf19d2459c0e8826504a2090c8a28dda99bf03b40bf8ccb84a6409a397c09f1fca027c1cd832d1d790b66749872f1e1104be04f90db025e3a7469a832d1d821aa416c8f5a8e1b041c7a946a982b2055c70c90fd1cb50b66073818f05b2396c87e8f231c310b6608382d90d7601dc1e48f608383405c354412fa1b6027c0e08f091a5a018413280e9025e384c86e8ebd0e1a3cfa176c2ed22111c3687e8e571d32065c042870d084a109c79d8f4309363d02386c1570eba1aec03b83c91e8904be0748e99010a09940308303020a00dc1968ebd031e05f40ac91770d761af436091630eba1b6c382870d02de04bc09881bf054e0bf423184eb0e9a1e4c26941c19c0e03d477e90db013e3d740e08ccb1a163ab466f8df521fa391c0ab908d1d65337e0e88263060605648bb86bb211243540ff8247055a176617f844b8e8a1fc20e0ce0701ea3d7477e809f08960702226c6bb0d821b0c3ae87050e661132225c18f01ba07440308cdf21fa17640ab8e730896419c72945d999be40c471690fd031e037406180c500c2098c0438e7920ce394c77f87d7057e0c8c34186950bb23c0a716d03120ce3bea670c02f071d337e0c780dd00c2098c0438cdf19c205640ab8e351bca127c7168425077e44d2670cce1211b037413183c90c1e01dc391c7230d853d761cd8e8a9c73041c3ed4cdf99be17447194e07a1b6027c8468e071a1638e46fa90fd1c8e055c81890671d2138e60ac90311eb9381e8468efd013e0704052801b009e)) (q (ReplayFast.packedGroup 6 0x7440308087065e0be4024830f0276041c0ab82c50de61b8476e430f865e1cbc187432f9d92055c732430f84d6074403082f90092091c38f87570e420b14176ce73084a39d424d8e6a82cf09ac0e8806102cd090e76c84271db9059e121832b02cd090e70f81591d85059e0b8872f05da0be40248243048e06cc38f8757061e059c08281590de613cc76e416782ce38ca176ce2b02b23b22121c2f9048e1c7c3ab8721057e054400d916d01ee02920b8c1711c9a05646f2417182aa055c6ff4167884e38da09dce73084e39da027c09b03a2010401f81671a16345c0b88d0b1a7609ac02780f70275013e135804f014a04ee3858ce8809f013c02a8ce90276347a0b8c1710e32090a0b3c04104523a7c020809b0452089486d826b1b8a3b0c777813b82fe174201fc041013609ac0e88167007e342c1978ccd1a8d00fe04d826b0082089486182ed1d223acc86d8da9007e095409d87c90aa615bc75383cf1d510bb602082ed01350dbe281852685db430c114822521b60bb4197826b1b9e3bcc7d1803f04aa04ec3e485530ade3e541e78f9685db33048b2875482cf010419b8d3b00820cdc74f804101360cdc86d832f02cd026e01a80411d26026c691805d0d9a3aec073815902ae3c3c7078f1f1caa43f424e8f131e420bb4218849f1e2d0bb675d818f0092003c0e7836f1dce41f41764445810e09b402486d90026110e3b783a086df021c13690808093021c13682f921ad00d6020803500920dbc69680e7073a3af21cfd07122a50e7619b8f2e86df0104024812e83e30cac7614109a00a0e32024c035009203ac0738ed9006a01240758041066e3df2024c04102120104193804881c311ac24540498092038401a80af00820dbc0e88d4705f2091c38e90cf03e242cc6b3856f1aaa127c6b1436f84520c1e76180ef1ef90126024804101c2047c38083371a750126070804100920c1c66741679ed207440b3430781c2074402080490452090e6a38e3b19e107c60e88d471a020be42e990e9048d01260f8914103e234ec66f804921b633046e74049888e01220f8c337045205c6678817d1a2d01266a38d01058a1b8a01ac041009200d41958f2e82df17a434b403580923cbc02480e102de010474c8f3702e236ec01a8071033209c435d90892266395c1118ee91e8a07348a9856f1e76127c7a041719e6e3a6407b808b04e206648998e5700ce021403082231dd23d140e691090d7642243ae9153084215b47a3827d01b6069475e8f2320b6384a0b7c049008234b4097c2291e5d01260708041009204bc0b7832b1d3d05be195816f031e0cbc761416f82de0cbc1958dc508863b0a0b7c32f06563b0c0b88e1f19ae05ba0b8c0f7212904be02480e1008204bc752817104860c1c0f886ba860f1c1c6d44243809204bc02080e102e236a413581d1073a090c12a8e9104463a7a0b8cea502e207c435d910920fa3a420f8c26b03a2422486a8715060e091a0b8c1711d163a7c0f890cd2212088c74841f181ee074483e8e9122121af405480a50e121d8c203804f00a637d47538eb30072154c1e381f1025a0dba1a3c6650a061a6a097c04901c2010409780f701fa0d1c6e78ec902fe09ac2e88ef304463da21a3c72f04d6074417c839d048d0bb68b482ed1b3a05fc72642ed85ca36d40bf8eb882cf1d0c6e2413183660542097c04901c209ac0e8808700c20104176813f025e06643978cdd073e373c01a80710d761af484490d50d921b6c38a90b3048e0afc32c82fb02c2059c7aa809d0d3e38ac29c813108ca0d743af83470ade3e8a1cfc19919ba1cbc13581d1010e018486e8e2b020a00dc03886bb0d7a422486a869f0db61c5485982470a72196417d81610262119431a86b7059504be02080e100920bb413581d1010e01841cf839d048e0be417d8cdd1b9e00d403886bb0d7a1b04844875d0d921b6c382871521660afc32c812f1c563d54764817f013a06fc2228f9c825f458c097439d84d6021c030871d216a432c86790f700e201dc8598421007600d41da839d0ad237448738dd2873f0104070804905da332c1cf8ec919ba05bc84a8e2a82df09ac0e8808700c2041401b817d00e21aec36091630d3e1c140b781bf08ce1c421cfc08b00ce09ac0e8808700c2069486e8e2b020a00dc03886bb21121d7434f90b308420e7c06d8f9704fa3e9425384351f41332e13581d1010e018417c82470e3a42d483e90cb219e43dc884807100ee42cc210803b076a0e742b48ef721ce3be2097c10503021a7c0b7809d026214e41cf846706ba04ba660c1d10eaa0afc6e28f550e87200470f42ed84d607441768e6505f2091c38e90cb221201c4729803519810bb6135874320ea0b147b4810705da088c7794cc1a0fa3672024c041064e01223fdc5f30d2d1c661958d3a8e1705fc2e882231a3d1bbe29e855e8d8f17842e14447a1b63712024c0e104d6074404380610082012407d80f701fa342c6a38d1719d21cbc6b082f902fe1bbc77082470e1606fc00190b50d8e43dc222809c8093010402481098212342a0b8c3371d3d04261148e9e8093038413581d1010e01840208719088e1cbc0248ccb1982351c68b82f90ff61bbc1238109037e1c7c85a908f21ee1fc46688170999709ac2e8822504523bba024c09304d607440bf91691a2e3b2402482f9048e) (ReplayFast.packedGroup 6 0x22b609381251159219e40988590252219a6f7c90f1bde21d40b28f099d76253a72bc23b07ce3cdc72b82c51e113c361f385b29e0711f4780c2b91dff1cfc3c54def9bde21d277ec46d09c93a5e11d8e969bdf225c77e808b004a0064047808d109a04cc46681251af637b412a8dee9dfb022c0128019011e0234111884d026623340928d7b1be2094c6f74efb819200940a84ef989d2135277bc7d31de71acc3084eef84760c042d78eed8f821d2a3e7c7cf0fa53ba63e987af0aa93a0e045808f011a368c74181831bdd3b9e3e085ae861f10ac1874ee18a76190a76fc6b90b5d25260b289489dbb024404684730a1a139a76dc091011e1b1a76cc4631d9b3fe426a4ec98c8a3b0e0b285d89d830a9c8074ebd89da135275dc091011a45aa75cc6491c8d3ace048808b08351cbe397903e8d631ac423d4eb1a0761f2a757c5e10c3d3aa632286729b6706046d944d189a214c47fb4ea78c9640ea752c23b0fe21d1417e4e9f83ba077c3214e9d810e098c36b4e998e321012749c089085a1d72748c271034242c273cc1ad02ed39de32a86889ceb069c06d4e7381fa39ae0d480da9ccb09dc35f4e5d809601fa61dc5a30b3e30ea72dc5990b3a16546194e3780ce38da72ac5350ab1394e20584091b1539363228e478fe63f6a71dc6131c731acc3f34e078cbe381a0f8c1f1074138de03584ae9c5b10fc34b4e2b81ea364270cc425077e0c1e18383a4807f16ac01f409d88160272709c0550271383e2c182149c0f130433c4dff811e0a0406d4de58206041c6bd4ddb80be41e26eac059006109060e782550481374e131828f214609026e8c4330ad60e8a6e7c60d0529355621b8d548293064484f8148900b1e4c40287910f8217342d686290d0d029e07b80a69b8311048004db79fba1a1a6dac5330aad36c63d28804827b04340bb4137827a006c09b4d9d8b9a1a226b4c37d0abd3596236848a9ac70a0c35f4d5586a20a4a6a6c6fd0311351e32487d29a771ac424043958c961f4a1c5c38b003e0e5230bc7d30d66185a69ac2a51a5b1cfc15b4d238eee105268fc46d0919345e3e384149a171abc3f087209a0318c42aa4cf18f0a1eac2aa862f08f533a6236849099bf17243434cdd870a124266bc7f10f7616c266ac66d096d334633682e8999f0a7430d4ccd88d6123a665c381092533063e987c10b6523fe31e85610abe01641a6838c917b11ac24647258f761c923f6c3850ac91f963a490330de91f3629e85be8f930fec26f47638702157a3afc54100611d5627684d68ea31e243f490388e870214044850b08c61e3c397d03708f91c8632790388e3f150429f80308e3b11b426f471988e613822f5c5eb01b51c4625c85268e1704b40c447078e560972380c35b08311bce08c81768dc71bf434046e18a7a158236dc085010e23fc45e86cd8c961b3235ec6bd0fe11b363f882a70d7b1d1418046b78a1a1a6a353c5e10c311a7e15383008c6b075412545d38112021c29c45d18fe640e22bac453082515c63f190388a7314d42d9450b88c6136227cc28121c513ce332869c873b01843b690ad20da42c40059152865f014c053431385f20c4a187c34107820c361d18307a28601d217dc05f0fca40640a542ed84ce0c32170c03b01d20f1c03a42438a8616fa0f8d14300e506de089911e82e3142c09dc47309bd04be0d5811302ed037e2a186008137199434c406f833a0b140a2404f88e613f426f404182ee05e408d84de807f09440e790a4806b010401a803f1e1204bc696839d1d7a05640ab8f2f1c263d0472b849d1e8643f479b827101ce3a640c7808500c2127c79d84310eba1aec03780750072013a037c3c11e89013e1118ee8807f00d4020809b009e037401f80e700de037c19a8db11d8609ac0e88061212a3a2c0b88dff1db604ec1958ec88277041404382f9048e1c7435280a500a6127c8838ecc807f00fc0278041060e04ec11480ef1ac104ee1148d16809f026c01a804f0ea204ec7458ead1d3e05646fa81571c8e43f475281931d5e1274758826b03a2018404384270a3a1b5c36a906d21fe1e5c1238715061213e209dc041006a026c02787510275027e301809f0c01059e2a5917c827709ac030813b02ce06340d881b5036e021c76c82431d8642c486582231d723b7c01c83c900e9059e09d816704d60744030808705da07c408590fd02a23e047618f7d19ae3dfc16d82e109320654213849f0c861b5c8588f730a6243fc85683bf074a15d41d082470686445a176c13b02ce0bb487e849d1efd0bb609d81f183e206de0ab832b1cb904ee0b3826b03a20184043872f027606dc09f81b305da3e747648cdd1f42109c28e8f9f0dae1b5483690ff0f2e091c17d8715216619641658741093e13d47cb84cd0ae21f52176c1d100c20124176849f061e109c2188fb2861f3f142128fb685db3f0c2138fc6836f059c09d872f03a2018419781b700920c3c0ab82ec888f15e42bf8642861f074413582f9048e1c748508e4d020e0b140a5413b8e5e09ac0e88061010e0a2c09d810b02a20afc336830f0d4e3e747648cdd1f42109c28e8f691f3e1b5c3ae86d5059e126424f906d21fe1dec3cb86431f2e081c12384f50a620efc3f685750ade0bec26687ad08be1f34309430f8e5e1274253830f00923e7a187cfc3084a3ed209dc72f04d6)))) (q (q (q (ReplayFast.packedGroup 6 0x35d403283bd077e35cc1db8d53076a33b41f68cf7020601a469380d3019e18647a5867b0322054c76a810704e2146434a8d48820f0ef41df80651a260ed46b983b71aa60fb467b8ced1aea041c7a5867a87db122426441078322132c0818107028e343c36f84dd0ee60fb46b34f418cc63d022e8c64f0ba13e063248f6087db0d041f64f7f832e41ea7b9c0cf0042414a407c66519f9052602d82c504e2203c0a44f698c8a3d863f986769ebb1f847adc737056d3d560f5855a9dab20246ed4d1d80d6019469c83bd1a81341e035806519ee0ef4677430d802600141864ced80d6019c0328d07077a33fa33dc06b00ca34741de8d148cc314cc2aa414380ce019467641418286050483f42f38cc20bcc33d4d7580d601946ba8fc10792356a6bac3bf077a35d2737c06b00ce0efc73781571da9392e035806507b9378e3ee8db49a27197c6964cfd80d6019c23584b281bf163406f858e99db378c6898ced00ce01940a98cfc9a27019c6f180651a25378e725815702b2378a725cdfd02aa392a355c6ab040d3d4e681815319e53d2e06780c1039136de6db879c9e87196c6964de782ae05646f34f4180d601a42f3858e9e770f0473e48639e5620ea408c86310213cde77f86f49e5f196c33d4f2b80d601a4792c53b0b193c86360876b077e0e84003807285db064c1764f1f84ca3762350c6a122a53c760e68f1784e6454a079c48b0271011e02380f300fd3c3e80a82929e0710fc1494efb8bde3b462a185869d930a1489c4ec386960ffa75fc6670d313a5626781728397065c0e54e8f80be067c36b4e8788ea0d5c3214c9384d6081a37fc19d02950fd61fa8170820f065c083817d02a61bfa2ecc6530a0617646d18b7a950b12fc29345d98ca22a1453f83470ca22a142ec8c8f060618b47644a85868e3f4c74385d9060618b432285ed19263b0c5424e87868e0c0c329862d0c8a3a947408aa49d0b071c2954e8186320d1a2ecc3470606140c31686450e32057c2ec4e59887616dc1ab840094c3140c38847918f821e424f4c7bb0e69262672c89e9131204a453049e9824a04b44f44e59935628b40938b3290232044416812d1031218e72c88550252218a72cc127024a22a2724c9bf0b2a26f26fbc7e10f5615526f8c5e71bdf198c34b4ded8ca219c26e6c46b0cda190a6dcc5350aa93696315862d1e05368e33383190d35366e23984df1aaa12da402c1a71bfd1f1e27687c70c5e18ac2d690690d0d1f1e27688050f8d34b617b867a9a0314ec2af48f5813223c63e98777082d23a633684ac91cb40cc3d38d0105711f1e27684d28f8b1f1c3e248e38b9614dc2d648dd86e60e0c018487b80a602aa42dc28b0c25208e3258f0e903f14d42ab87dd9a5a1eca33fd033056d0e7e1d6858c87270e7c03a4081810219fc411890e830f3ccc6e482531e9d02060bf87dd02561f740c3808102fe225c43a8eb30122022c047808d1256026442d823b12ee02841c9881f129d0e4e4b5892b0196032404580290032219c6fd893d07260c8c4bf83670612373242dc08b011e36e23eec0810cfe05fc3ee8eb310ce253c44b88751256022c0468099103f05946d247dd9d661f7240bc66320a1203618186988fbb05fc040867f112e25843ee887f12f51f76495893d012200a400c808f08a61f744bb80a112d60e4c1b38f6e8fbb08ec798467f82fe0f8e32f867a8383114c8274187810205fc47a818703823aec4724239a08614820e0c85b11d2032405f8025003202340b2867d11c6207c0e481350376049c6f54187810223d40bf812b898219fa040c17f1df6024443d88171c9a216c47488f10102013c472408191c62034322808b0102023c04681650d021fc437e878d0a163acc46e809907c6368c6cd8189030e08e4095812303821f72478c86711ca0594048808b0032023c0468e951b4a08ec12a88f11da23a3a6d0c3670aa9205e40b8e4d10b521fe14e8620902f05fc43f8e4d11c6219c47281650a36032405f808d102e207a44ec5df0c3521fe43f8789113a04b423e862b1b3f40e475387e0913b191481d87e11fb6227243fc6450fb121ee726887a903719142e84817839206ec743417f85ee37bc0bf887f10f621e440b82ad0c8a206c42947eb85721cfc3f590389a2313142454cf98f5e1cea43fc17f10fd252615281250571234e15282b882ff0bdc6f7817f1047208c469485d8cd24562411c64510462284152885d1037049440d82b890db12e445e48138c8a1a020bfc33305ee37bc3228efb0122023c0bf885b10b2204c11d886d014221a40f58f0e9027216432288130dea206e39f87eb1fb1204e40980bf0032023c41889491c920554688881b1d7d25260a9815919f2396440dc4bb00fd05fe012801902663bec048808b011e009c0468dad047605fc6f68df11b36367c0a98843103602840fb883d03d636820bfc1651d7622cc0b28025003204cc6d6823b0122022c0478027129220d4050812503ee251c0f58df702fe35fa6f8c25304aa060c74282231d0137b6045808d1af6094c12a8df1044637b2789c64506123f8a6a6cd4d0d013c3e39c90e49d0714d42ab4dfb8122023427f84e29b5b023c7418dad02fe06046fd4dad9d06022c0478d8302fa36b24a4c94910d93bf61f384d2915b118c23e48678122023477e483190ce22b440d812d1061) (ReplayFast.packedGroup 6 0x39be14086be86b309fc1ac4e6d9fd2097272dcd5b11f539161c7848a9bef15cc1864db38c5e13626d5c4bb01c1356e04280870d3d356629b8cc09a8b1be415c4d378eee0e52699c1eb04b91ae632586b88e0f3fa412d45d38ba607ac38387c29a4b192c3404d158cba34b2687c3191d7d1da63b48001001a07c2681c63f0b1933fe0ab8da699db03a41864ce7a0e601ca350c251225d0c3618686a0992707446494cab8cca11cc28684ac97f7143438c49798b3e16645fd417d82fa36cc74649338b42166c2d28caa90c70efc1f646ad8d5a4082427c6ad1ae5202658a8c13025a294a356cf970d591e6e2c985a10b3e30f23b8cc351cb630ba376c46d09c11ad60d7813c8d17151c018467b8b763a622fec1db0dd90db602283c30aa60db22fdc11321b1146e2a483f90b7d120e33485868797074c10a42c98bf603642fe405380a602920a4c6510a6637dc33840378ae63c5a011c0670046019401b8ced1a0500de01b802300ce0efc79d4023804633fc16483b502920f2c68984c88797047c1a241498592047c436868a8207118c23d40238cf60ed401b82c9023e0194081814902aa008c4368f4b1a31008e0118017072225e403480650796120c2b78d24890724cc09488ba879701946b741499a261a2c081867b1a1e20dc4318ce70fd1040e08182c902a633fc68988630fd21e943f387711092191428d83b50992120c0c8867b06b600dc035806900ce147c27484311a3a12dc7db866d0cca20fc2ce83cb02923c9a345c8110591040e164815319fe20dc26082c902a620dc1da819106b6040c01b8023002e21246878391105a051c373879b10121a2c81c84310d6a13d2404c64d0ca23cac41f468b8592054c4248d0f105a20240c8867b06b6040c01b806b00d240e43f087e70fbe1e143b88fdd1a2a213c34586870b9210cc13a858b1bb620fc073856b0795345603580670cca140c25b846108f5343e68a82c88e071a1c7ef90388cf70b2433d8153101200dc1de83bf00d201946938d0f02a610943814d0f806e01941df83bd1a1e0cc469b467b806e19ec6874d15823e21b233dc3bf066619ea684d0430a451c0e081826503221c0a35ac4630d6933fe737803682fb060c0be8daa901f019c03584af01a6033c4074ce78f4a148a407cd1f101e1462381c0ed1bb511262d4824a820f067c0a340378e0601ac22482c90e0600dc19b810702aa0cb4083806b00d2339c78d8fbd1eb23e6c13280eb1da9339e035806907923c647ab8f9904ca03a476a410780d6019c08343ed9f560f141e38fbc837f088c2b04037806e1c0c0358ed300d60f2476b41079cda0f247384037859201ac0608017020e14ac01b8ce7014a0fb201bc70305920564083852b0a36039c01b806b00ce339c03886c10e0a06fc0c8818f1c89339e27e8f72820f3f0438182c902b201ac0838f231d55041e38182c902b2041c41b470380d601941648d391a1234543818ce701da0cc46994ce78a360194035806719fe054c7df470380ca01ac0338cff059234e46848d150322040c0a9814721421c0c6ab80ef020e339c0df41078a3a041a684c06b00ca3564034806b00ca34840338cff019e030401085251ab60cdc1968d331a8a355c07884270fde05dc6844fc1819e00840bb4fbf80ca01ac0338cff0322040c0348d211f7e06fc38190a100de0c946a24fbf80d60194673c18319cd3ee631e84909c630d142644ce79c62339a7dbc06b00d219a42c64e89877a3a227dac3b71aa538e671c86108faf0b143eb4fab9f520f247d54e698fce19da161c1571cd1052602d80e702ae202442481490586213a7d2c1cd03fd347603580670c7a18dc25b478b8f161cfc15e4d0f80ca3e9468e8d0f1a7934767d283bf1a393e96032806b1a7211262248f748d6b1ad423d4fa381d209947d0c75d1bb61aec001807085870b0c82c4529866614a2737c06b00ca3e5c7374f9f83a237622adc1eb057a33e42ad4f9787820efc7e54f9584d642ca76ac19d226539be8108d729c63030400b80a49a1f0f047c442c99cde0b22683c62d057133be3f0873711a51ab67dc83c91f7d0b260358065059233bc71783c91c610d16235849085930b241df8d0e8687418c88442c980ca341c67942c38ae609cc85890ad074e00441a28343218e0b2416186710d5a1f7a765c5c9199d3a261dc8d4e9cdf008400b813290c7212481c90490cee193441f85a310c5399e29d85609b5f18f431b84b29b4f09c48994d758cd233f26b3c3bb1f5d343e1e08e3e8b1f1cdc15e458b8b1e18dc2c54829801a0e9a224c3c91ef10fb61f68e89030236ba1f6c18302fa369a083c449078a041c1da8d1300d6019c4148d0f1e9639bc1f68e6702ae3b2a687c82908920f24083806b00ce343c0aa8e709a1f041c22483c900d638c2422cdf70ced20a622483c50792041c2278455076a344c0358849105219dc3f087df0f563f744228d0f107535262358cdc9a1f3efc7d58385099125e63348f2a908b2114330883f12f217242f3884f19ef193c343497980d601a433485910a621552224c06b020e019406780c10892072468a4449876a344c035810700ca3564264806719fe113c6ae83c31a960fb46778153109220a42d183851075041e22a8107077a344c4bc867708921f8222bc1cd1e3d11263578978820f112422784571a26)) (q (ReplayFast.packedGroup 6 0x8ce1198e5d045947de2cb8cb4a3bf12fc8ef51f583d645da2b8c571207d47ce3238f60a3df0d9c8f751f195ca07ac5b8506fa0de3a328f7c365181d3be63c68ef8a3db14dc2d751eb8c8a45cc2e88bc0a3d31dd41f750fb820a43ea3c8c5ad0f22135a8f3c4bb22fe22f28b2d1650aad1a2e33486430a8a1a2a8f2c37b0831082e2a3820a86eb0dd42484db58b2a36d2895c6472255478e3238e469cd339a42ab4e558c8e17423eec7dd1ca9472632381eb239240fa8d3c4e9234d47263d39033057a0adc08f8631239212428f0c4bb11790ea633582110a8a0ea42c651df875a0f522c8c3b10b21477627689f4a3b7179c30c45718f4e15c431485569cd31ebc73451d98a2a1a5a8ebc29f0c393fb63388fed1d0511fe77f847e981b0d9c1b28c0ca3ab403c8e9c11f239d474615281290571473e25e88bca0e30eb483851cd88a63422793c1291e4d472e0948f96a3930d6c2ac4db79b6e14828e3c657217d4716323903aa38714d42d751c18c9642fc316900e8cfb0bdc33e481f83d6207a8dfc649209d3b9e3e985351dcd46f63c885aca14f01ac85351bb8252468285bc647216d3d5e0948f569e0304a47804fe19fc240e28dcc283013546de3318698a36b11d485251b388ea190a8d8c6451f3146be46e855e9f07078c7c151ad8b9e184a8d5c129201d46a621c8400a34f172434b51a5825222b28d1c3ad07b94686152900e8417082c2c6519f8b9246761d68482a337102c30a439f8cd60e7a8ccc53b073d465e09489de871b0074017838c8c4f0f9c3134ebd88c63af28cac1f50acd464e2d28ea8a323195c344518f80ca01a41194825804620928c6c64f0ca619445e3518b8a6e172c2d751898b4a166c5b351878b4a2c5a8c2cb6b0b4a2c62589cb130b4a2d4a8c1c46b214946060fa8562a2ff047c8074cf78b9a33da3e3c3e70f8d45f63ff8686a2f71ffc67b51798cd6084429d85889de71f9c22885a51de538ee71d90eaa2db11ac8b64fbf823e3efa33fc6310cfd45de89f8ea8a2eb16947cc51738ca6367a8b8c4530132104a8b7c53b0ac545b625e848aa2d707ac80951678ca23aa27adcfef0fc218c47ad51658c5a1f728b1c4ed217d458608f88bca2bf06ec0c250d58c8a4352371c64b0dc5457622788f4a2b70e142af500f8c96403a8accbad15ae45560f590d2a2a300b400f81329f8b19147e2514d8c8a391c5e05145889e147a89cd0330f4e0aec89c85589a8b0a940928d450311450e2a081f30ac13f166cf903f0c5a3f122c7d03903c6163a8a0c6690c8544fe3169030a2730d6c08f8490a26711b402c913180aa1242339c6510ce53fde324903a8aa315447fb512f8ca2367a896c4630d6144ae0f58fd4a25304a46d251258132062a85bc1eb216d448e09389b4a1a70a943258f829e033c0424047b78f6e1db23d8d0d30f61435e32490d6a243088c31050e18a661944870475f8ace15841c3875ea23733e415e51178cd60baa889c12d0c921a043ec873f0f1211f4240863306b6437415d510b8a76438e33590e28d631924358510783d642ce8598fda9ebb0a947ae903895f7192457d47398c921ce2881c4730959196632c86470ce7165433951019e722c6287fc051015543f60f590f7854a0ada87ac1eb1f2d43be3e987c121dd43ce0f18e669e4f1f643c486810e7e3c9a878c1eb05793b863348ee0a1df14dc2ea85ac882b026420a4d359a6a1a02874c28b0c41348e04c8d230e7539b604c8e6c9a2f026468b50d1854a43426f6c5951bd9438e108858ca1bb078c2b350d78fb21ce415c87890c6611fa86ac5d116dd434e3c4848095f7391c57d50d183c60ada866d02f080143160968da59b4a367a861c351086e100285cc3d5009a0f7248bc023122d42de29a90bca1670a947ae50ab810a020c79050a58cca190a851c58f2071427e2cf85a3163542560dd8d08a11b043409950818c8a191c5af49238046248a83dc6450c96232283cc02d003e04e283bc475006141d60948674a0e308442c55069825a36ca760d03d037936ce3258ec08c4f36cc31286270b661e4426c4db38fe233043c68db2a05f0d5c81750678b3237b2831c63d0c6e12b282dc5a50ce141461be8d0082f706ac0bd504383c61592818cf5d0ced40be1a5855ea05710ec3004f618b3e3d82683d03b207e1f848198d070ce1409e3298ea88b0f14ec2c350218dc6062a774c5330b263ba23c5c78b08f9402632a85cf0d0d161e32e8586a0031efc81982bc932304b409489908b1f163c3f0484f88ee190a356c6ad109d3fe623b814d19a939ee0788e7a9fcb40cc3c74fe3824e19d27efc69f207a43927ecc12d0e5d33be6778fda9f8f2a240968c7a9f8b40cc15c4fc38c8a192459d4fc18b9e39da7dfc1e30579186e2e4861a9f5719240968f969f3340ec3f090ea9147008c4514f978e720af27b9c7e10ce1217e011885e9eaf1e2c240465b8cb61a6a7a5c30921be3cee87986889e47191c7914f2788fa18cc15c4f238a6a3302790c649025a353278cc12f096d378e2c98de280930664024467b887619ea0a4c59502913c5e0758f209dab03c46e74e9180c23a4270cc0eb1c310bee0cf82fa862709b41894e8987823a223e3c5cd0f8d3a560cd8e949877165461d4ec982b23c8a3fac0ed0fe9203e436880e9d7f06c47644e8d8b2636d2707c2871c1d) (ReplayFast.packedGroup 6 0x38d62208dd29c53150c87d4e0d821a04442704a1b8ade286a705c5bb049537de2198df69bf30b242ff84410d3519e6108822c898f131c33c4de192d6225c0f588cc9ba70a243004d25805604ca68ece9f049133ee21c8ec299eb3a7c369428fa21a0a3a676c09913392ace00d8ab299d70ab417f4aaf95321bd45574acb835e05da41dc83b19f633aa563c1b9158b12e42974ac384d2417a0e7c1cf04a2374a560cd851afe407c6c14ab3805a0e3a54fc1531b0d2a3e13182948f7315b478e87170f72169a50dc39d07462666006897180263762443c73f1a490d5e1ab84e509c2158c442c34b2351163e21a84290a3d123e247862922c9123e7ad867081e7344c56480f30cd22b142ca8ac30c6e15840f1866d153e19347ae8a8e81e703cc5478d1315922acc2d28ac70b462b0c2ce8ac523b6286c565864f1cce078c8518125133103ce5478d13159203cc5638599158a0eb42cf8971158503ce07983ab1a262b244428ac50ca216545618887151e26642478ac10252163c09b83cf1c4633d471e8ced2242382a676c0eb0c0e0ed40f180390dc201d486686c51c6a1e0c4b1c42308b9163e5478999091e2b040948d131592163c2b3448f951e344c564888708d60e042b3848f03c6047c85140f39a262b244428ac50b2a2b0c443899912c62b042358381246e12cc247810b01e5258e54781291a26369456448879a262b2454784bb133244a45604885910e22144b18acb1a26342c56449639be2179c28b91d712c525f602c81f692e314ec733858d03c608448598a9e92c70eb428a858b041e036a2a2c545075e16322b8c6470ae10d5e31e84e109ca0d5c8d4495d8cca1a5c286895988720ffa4abc5cf0b323c4a4aac2a51f0525062a18588925f0c5c19c491788ee12ca485c0591a0904ee286813a91df191c77348eb84ca33b2473c05d223922ee204836c90b710ac1a083a083bf093412481df0b7d21560cf814a907705640ab8de0901f14f42e046eb8bc2170228cc1f7045d13be074807489031b040394149829220ea232c2a705fd034e3f4906681a3197c06880d31192197c33688f3054a248c25d917f101d034e06886690cda07ec069917311dd034e068866d03f6034c011917311ad034e332866d01a6033c25d8e370a3235941ad838122e6052447541fb8042005c45184bb0266203a0a0c12d201d034633286690cda197c0a080d112e1056e096848081a3232449c8021002e212409c812911e625f406880cf00d601a448583230dea0c2439a8e0d1c523f742b98e7682831994334866d0c9a216c44c88cf117640e43f087e90f0a1bac3d28021002e04e440c88371152202c06780c100d20724408885508fa120482581bb08ca13bc291815b02ba37e401d80eb03fa07ec0a0485b8cda216c46f91291039216e32690390fc21cdc40888d2906f344c4ae883712b2216c9268956916b1994035806708e6255241bc96311ce250441b84bb122d20de49788b51a2625748948836928319b4689895d10b6255c328806b00ce12cc67e8473125e250441b90751169258e0348065053a08bc45a81e31a2642cc4ae49558a1a12da42dc6691a262574035806900ca162c7db8f2b0b9214c468e895509d2258c4ac859f1cd219dc0f187e7045e1acc42d496380d601a42c58f410b921c0c4b1525b8702340284dc2831d3e092a76ac2691da90c4e0cc8312a103192c840414180be0502222c19908893c5e02f909a83e31c4c3608071000a454a008c1571e2e0efc80b87db0022000c0f85259810a3dfa025c04b208134ee3248d3aa4af049c39752558cc617e434c52538abe450c46e5251a08e1be437a524f838e4922926c6450fe6419a925c2a70fd704943f545eb8bd217aa739c27d1ce5492618e831b01b5460627f852a9cc30ac4157866b1e5614ec1d488dd2302483a69fce231a7e0554730441d8116024420e52479aaa1062922c14d1b5d490e0a684b3244a12c2175c14d05d54906174821905dd48fe9079212a47b1904668523b870e465291cc53f06f2157a67dc15902a633ea91bc389232948d62a081f304120abc0f05233848a085c2b092318c7e18dc174522f8972122a2c0c5810c8548b6335858ca457015c09c51b38cda46ca59fcb3102062cfa12cc23b04b148a627e871893d327a42d75227870a107a90bc37908de124287dc5df0b81213e334884e9a0b02446824e5184ee0932701c277049137a611d82fc9a3706ac08981509a0b0d2c01847d58faa380c67a81571bd11f563ea8d0502b239423eac15302aa346a3a3d21715350d561aa83fe899b1d1c3ea84cd05fd3f0e3258fc2a1f309b487c44ad9aaa46a425650f985f243ea36ec1050dba43e41895225887a0a4a90ad21515cd484629e87cd0b8a0754908522388ee0472910d1a909c9487e01c8e18a43b19ac9078642a4370a9c752521985d6045c3215217961608ec5b65215997a08ec6054d39877a0f2469c52138cda213a908c5c50bca0922907c2af056200c27f0c64f1fc148367a48fa705f23ada381c64f0e053e8e0308fa2a41718ac23d52098cda11dc15886428ed3018c3b4410f821e04443215207854e0a945bc404983a20122902c47909c1480e3238f98a40319a42c44131896604c425651ff8c9e194c5e651fd8b2a167c5b248838046220a8fdc20905d547e65b885a11639))) (q (q (ReplayFast.packedGroup 6 0x1ae6012801902651a360c180f3005223142cf88b883073aec0c18eb301e600d401480250032023c09988b902fa165471488be83073acc0798035004a0064931813302fb22cc42c88a711860f9c0c140f382fa00d40148091004a006434688670ffe04cc0c180f30d7210748f2883d0b46209a079c7ff024a03ca35cc029011e20d441583e71086498c3da41838122022c04691690d723a2c0c18da88fff00a43ff86451faa44bc0f18e6710d51ffe01488692256214a3dac83d1c521654420468d8d1a00a235cc091011602348b48df482fb00a40be868d90623f120bec03500521a342d285990d72022c0468fc50f6a04940be84bb104d1ed6430925b10d51e2e0928fc48d7300a4346859f107a3f140928868883b0e1420e468d8d1a03ca01ac02910fe00d406486b9108e1e2c68189210b3a25bc29d8e670abe078c1ad83851eae24da3c5c03510fe1ae401480c9108e3aec4a589670b46248444781eb0d5224dc23181290f151ae643f803501923aec014859f0b4a166435c883d123a1ed435489308f6b44a401446b99a06247c48a853b0abe0d6c1c2912d1225032601488c50b3e16942cc88b9114a414445f403590fe3aec01480910116009400c80c9006a231445988a70b3e169445c88a524c6230c1f38879026621640bf80991062363a079cfc5005100d6064803501e60064012813310fe00a4418817f0d1a1694413812510c11a36423812510dd05fe2628cca81e7006401281331d7605fc19a808b1b0e024470f808f1c22498c70b8253111a222c1f380f2806b0064012813310fe3aec046868d108e252c437812502fe37cc0b280348d1b3aec0dc80290b3e20f44348947024a1b8c82388fc8193032405f81c88cab0eb488545778c56206a01ac02911fa167c4834029805200d4784455990ce009400c813489a713a46d14035805221d4014884d006a25840dd80c9017e0724269884d004a006404688cd026604946f544d382ca243a1cbc3811b55027e1f391bd09a501b611d88ee805301b401480250032009c68a8f391e1d00d6703809f1d6624ac44b808f006a38a44bb8091011621d404c8397129e0f9c6dd85198476243a1cbc08d2451027e44b890f12f600d4036809f06060d1c1cb897f10ea25ec06680cb0116009400c808f011a16a411d85cd0c023a6c6de81650302253c70a88670269027e43a808f0102243c01a808d013e343c6fd83190bda253c4bb81651d2d027e487897b006a01b404f839792ee498c4b585a1075a249204fc97b12fe03340658091011e02342d4823b0b9a180474d8cd3013e3d1a06fc64720d5027e3ff85cd011a1a342679229129d00d6466864b011a01b44b983970122023c04f8eb31256225c06f85a924c63b6c93585c312d637844bf85310c42172432a828b238a1a043e987b50e561ebc2bb825f0ab207e4206803481bf233444b808d2452253c759892b0c9625cc4bb83e7121e08ec6ac409f811a0334914894f12e6032c4bd859312d6498c4bb85ff0b963f4c4bf8655112e14dc466890f0c96024404782a704763bbc8ab8f4680db037c03680cd0196020417886b90cd6084428c92690b160a7418c809e8d73037c6958897119a020448782a705e201b400c802712e61ae414e823503c607dc9318ccf12ee172429b823b1dde16bc3df87c320661cac43a82bb0302097235ccd2b12e6225c48788cd12f6164c4b5926312ee14dc2e5823b0d7216ba28cc019004e19ac1088f250a31105e04c841687db0f041f64d2b85e602020b1c4bd208905860b0816320fd037e04082f301bd340e1be841c81bf037c44b926312ee020404782f1121e08ec69580df1a62225c9318977121e08ec6818973019a032c045808f1e16086c31085ff12f6172c7968dbd04ae3baa785c0df1a62225c9318977121e08ec3108d0312e6037c9318977019a032c04785ff12f6172c7858f3c9a63340c04080df24c60334065808f05e60a744bb8973121e17fc4bd88970476172c6988f3d043e3c2e2b78f0a9abf15bc6af4d038102442c06fc0df010118ee31d8d029ee709446c245539afe154c6c540df85e63dcc4b5887f12f6164c4b9866b0422037a7b9c2f324de25ec18c881712e6243c76d897724da3dca937c31905e625ac333859312e60bc49344f7392d6164c4bd8f730c3149b611d8896a4d7024404785c481bf033406580dea4d308442c6863f05cd05fe178817e89cf11cc273526786fa107c2b3907d0c414996017802d05653ee61c28fb90fd92b2e2728acb09bd498e04780910141498628690ba82430aac09082b8a47f48fc59d525f897e0dba92ec4e90f9149368fe8b590b322d7291fc367165946a631882b6a2ff17ac7e9416f8a2a05ba8b2ca73025a31a2542c501150944864ff911d8b322802886c9b303d6280a87dca67025228d2561c0f115851e461f38790a19b0a9c11d8300a147195c1849054a0eb150c2e0505f8a8617b42e04f738b9223ba78ccf1909cd1ad627286b509bd20362e4880c99e333c47b944838a860eb42f684829f6f172477b4ce1803a33827aec5ed1a1d398673082e69eb70e142454f41a47e00c2739c4411ce53c7633285170d353c4e33185ed0b112c1615482b8952f2a5c582823b16c52a3e074860f151d3b9e14791089cef167c53a4e6990da12e471ec057091538de18482ad05f9) (ReplayFast.packedGroup 6 0x69c6be80af02ae0c461018ce484df080c672826f010a35ec0d18d7d02ae0c42137cce51b1209d40c6826f02ae361c6be821d043206a46c28d971afe36540748039086a13c4473426f99ca362413a83111afa068c0d48d7b1b2a10d43ac80391afe085c13780e91b091d660d48d95086a09d402f818d20ba03a4398c7b91b090c4614a8d96815f080c0da8d95086a06b46bd8ce501ce02bc92c42958f720a52176c3531af50a563988d9919ca039c6c4818d01ae03546c2826712de0afc188909d0d061d6439982ed052a181c1ac86030c02360c2c185a905f236345608d7b0ed206bc6ca496f99ca362413380e7114a35fc01c8ee704a2360c0ed8403017a092c6c685690b760c3c6c7473199ca039c6c487b91b0a182c3fa8731114a432c8848d7e918b021c6c147b9843a361a188c0e7221e0c423b4c0e7031a0f04218876904ce085c6c24709843a36142edc60b052909be042818d0e124412057c0d70186033c67280af04de09d41348d831b12361440281b1035a35f46bc8de502ae085c1a18d7e815b01ac01480db1bfe0a1413d8d831b02361404381d11b5a03a478f80ad09e30f246c8445f84e6108421e84370bb636546c88d8f079203ac46284f108bd1c2601c89f08b4f03f46634553887e17fa22ec21f126e361219ec1ef040708846c341ef9b2e03e46c085a71b2608041018d8d07a2117480d8e5d1b06007c0198d7f0aa607440f742039b2625fc6ca82011b16169c6c08d97005203e42b783b9067a10c41d1876d215a41b43bf8f951b060a0c1018d79198e10ec6c88d8f128e3614078860f104d080e6c08d970ade364c1008d8b07720cf44bf8d9508620e8c3b6906d1f2a360c3b590170b4e080c1628d871b12089c11481a71afe25bc6c242038406003c42a41ef9e0615a47ca870f0e12361c0f782291ee5169e2d382011b25169e6c98d991b7a362c6cb8d810b4e1ee41e18d908b4f365c07c8e5d07a236442d38d8c9b7b365c305894a8f7335fc2a987b89b770ed41e382930692362a22ec43f01f2019404788050506362406d8cc704e2068c6bc8d7b058a072c372906d1f4a11724b7c283011e03e40328d9112de036a6d6c0290ade15b46c690a91b3136a617c81729ab33664306842901e215a413088751af2017c0ce82071b0209fc6c18e9d0f32176c34288fc840f067402f82c50d5642c486390cf001e081a355c00900161aaa698c60d1cf523f64e18d948ffb35e416e8d888523021c2c18d8d00c6365c06e80c70186031405f829119ca03e407d8d911afa3614212860f04c6094484c81951b2a23f46c942918b0636346cb80dd00720f0403a86bb0d861ff43998d8504c60944148860f1b211ff66c887fd084a10a46c685831b311ff66c880390ad21ff470c8d8c8ffb03f46be80dd00ba021c2c18d9904de1ff43ae8d79032a241a695c15719a705446bc41b7833e066c0ca8d791af606dc6be4a91850a00ac08c8a910c86484c3348214952300ac142857b123e0852531c767123e100c05e8d8d0ad20e941e08d96943b109c8014a178656361a4f8cd87043235fa4e1c49b1b25266e2b68d9688bb11746bf40fb80ca03ec06d4991810e09b4858498ba00a37524c0cd8705aa35e24bfc0f90a4923f60c888fc92e70ef46cb496f839a099421280f1088210ec6ca8d8f011225bc6be819512d63c7a4b7c089084a018c498885b0eda42b483690b103fe067c0cd82bf1af206dc6bd496b8ade365a4b3c0f91c563394498803912c703ac03a45a79b2608046c5833d1b3222cc3048d85044a169a4a5cd85128f08a46c3494181e2183c22f49379166365a498c3bf076e33946c982011b151ede16a8d868b4f15ac6c58553077237443db85a69243068c6be491f85a2361a48ec0871f3d23f624e8d7885b3004c01b40b9884a3642056c0ad0ada3e5438b875b05b216ac05c8d8e85b30b643ffc4291b211c8e3918074849b182c2b682650f02021c0058d8322a60a0438b824d0eb616a42eb478184ca376422b81d11afe12d67378d82872715b41c987fe88bb089c6c340b9817236444598d8d08ba12d447e8d88896b06840cc8d9509ba35ea22ec351086e182c25a8405080e16a422e82d90f321e0247ecd911166363447e8d7b032e066c48acd79120f129c6ca48fd89ba36540cf8d790bf6361a1c9c00100160e4a462c089084644ea45cc88b1b0d22ce76a856b077a109439890ad0749229e6c2826901e20efc6fb8d8111432284452c2191b0d22866cb856b243e35fa447c49d1b25222e4458d7d223e044c6bd8199111b0cb46c4488b831e346c6bd4879806e363243ac49f1b2521be3f2846490d7452425b4869853e1882430c0a5083d216607390c890a704b48d0484d9c92270a423c55913e1210e25586429083483c668483d829e19b42584835906a20f450e8129142d20f60928127152120d64cd8981025a264a415c82b1c6610346c8482b881e10246c748278812258a3ffc27322751ed62ef89408d1b262c5318129145d15664c89123146d060e07d817d809a01fa09ac3bf1f6903ce23591408193114c2914035813204b40c54029806a03cc34692630052032445988c30ab221646d6823b10f1032607988a08053132c01480350d1a498c0c180f3019205f2014c18301e6231434680f30052009400c85a50b3204d445f925b1149)) (q (ReplayFast.packedGroup 6 0x36340f7c57d0b0a190a05bc117022a00ac10a81131af601f405b81a981d63642083c44907e502de1018ce5035636642198569010a365c1e088b9215d01f60158261035207bc6cc829f042a01f46bc8115022e06aa03ec02504c20084008810703de366401581a9053e08542f780db1b2e177c2b481fd1b1a02ec05b810105c601f467283c1028e055c1d28d871afa1dbc10c86c512ce35fa03ec33d0442087c03e8d7d1b0a364454f860f077a2772171c261005606a414f82151b2e15a40fe8d8d01761b9c3b78d91077a0e9214fc1a90f723614133896e83fb041c0d481fd1b1e0a440f78d98852300ac70785b7241107be0f781a883fb06a40fe896f0562041c13a826d1b32360c2dc921283fb0f7c08381a904c200ac10a8e0f0485041e0d481071b3207be1348730838707f40a5410783520984080802b038610fc220843b1b2236346ca8d8f03de085415f8973020e35e442a81fda032216a083c02b035209840f78215022e0b8c16e8d892136041a0f7c1c30bee15a421d8d8f0882365421f8d8d03520984080802b0022092c6c1826d1b120c8c75f82bf05f635e20e1c1a904c20084012802b0022036c1258d8304c636140da829113e106d614f85fe835715ec2c041a99b0209c46c4826b1b0600ac36941a584c2109c27480110bf60b4c86c8d7b022a11dc24f84a11b1a190c1df81a51b1e133c42d876b0f2e13ec3418322834b436401685fb034a36140d38d9904e608746c041a7887616dc74c41a584d2098c6cc867b1b05068e0d0888b05a636220c6c56d04e6454c38b87830eb6117a083c26d1b0503b6132833d1afa03b421f819100c20f4405985690526355424d833b0692363c6ca8d8b1d26394c3b0836d1b2d02ce13280ed032207348a9871320da1e5c24d8d95084e3a3c28e891d0112360c6c785bb204a132c27a40118166339400883b51b22030c03f804d1b160f0c6cb40b380223644037c3c91b2d00466c8806f084e365400880af93863632037cd9300de33940088d8d07a236440838d7d034636240da8d950a3a03ac0d280b3015e36040c680c31cba01fc6bf804d039a362c6ec82731b32365c1e982ec8347364407581a5002236340d188751af1068e0578d811b2203ac059818d04e2453a059cd9101d602bc6c08085016635ec0d581ad1af2081c6c4406f820e35f46c880eb015e36040d18085000200246bd81ab035a35e46c4815719ce01ba0d1c1071afa364407581a5015e36040c681a922763654138851d1b121a8403b86c10e0a070a083cd9101d606940578d81031a07bc0d181a719ca35ec6c4808504e244ea075c0eb01de041a0d2c569002236340d28ce503fa116e1e88d9287a700446c68351015e3604138826b1b12360c0d681b50cf50bb66c880af1b0201840c680d51b1e20ac19f845b0efe1df43bd87650ee61d7445d83ef04d635fc2d486351b0507f60088d8d01ae030c149801f00fd06962b480111b1a063406b81fd07a60a4c6aa83491b1e362c04481a483fb02bc6c0827103fa3624350876905d90f4e2b48d93002236340578d81031a035c06a83cd1b2e362c1c9803b1b32239c0438089010a360c6c78d7b0b7606b478e8604834b00ec4734011815e36040088d79036236241388d91034a35f407783d319ca0efc212830d0ae636646c880111af206946be80ef084a06ac6bd8085031a02bc6c0806103623624138875d0ef606cc6ca851d07a633941df845b080e287430386d50f2e035c06a85690c061a0c27b84cb099e363c4738ec30076362a1e9c0af1b0201846c880111af206946be80ef084a06ac6bd8085031a06c46c48271216242b406183d300fe01346c583b70bc50f4e6c88425002235e40d58d7b010a06340578d8100c206946be80ef0362362413890b1215a364c1da83d31b2e43046c540119b22251c6be80ef084a02bc6c08061031a25fc6c481ad1af602145608011216242b44b983a4802302bc6c082651b0a36444a38d7d084a03bc0088920958302bc4b58d8092ff36444a38d7d084a03bc0578d8104e225ac10349479b2210940578d8103de068c0d38ce51af6362407587ee9243251c6724769a0e601da350c1a7036235f40ab8d78872709cc1c941a9815e36040c681b3036a06a46bc86a11b111d667058d8e8d4333fc6be40af831a02bc6be833d034606a40d38ce51af636546c480851b0e087410c8d971b0a35fc0748267007236442edc3c90ed102be18880af031a055c6c980e71af2361c0d881ab0366086410e8d891af636546cb8d7f1b0a099c0428039093e36341e0843111cd02be39880af052b03b407481079afa0cf467240af8bb6063406a8d87044208646728d971afe017405787590d86365439989211b12099c7498d8f020e35e40d28d7d0d420f2c6c18d9903b6382a083cd87044224846cb87591b2a176c84982951afa068c6f281069243176c849818d036206b46bc8de5028d176e35d80af06210f2e13485da815f365c398892101aa03a403b9109078235fc6c98d8d0796160c6cc849f015e35e2490c8a51afe1cc41018ce500720afc07480710d76424c1768d8705aa365c6bc8ff3052a24846bd42ed834e06c40d68d7d05da35e24b7c91f1b111da621388e68eb306cc0da81a91af20a546be47098eba361c396870889e310cc21a8d8d04df126c6ca40af84de) (ReplayFast.packedGroup 6 0x2f46c1808711cd01ce00282bf006e35e403e8101003600ac06c80c7084210f421b843f042a36546c78d911b3236040cf808901d60b146c48d871bb601cc03f832d19ca055c6be4073876a116c0838ce4800b00dc6bc807d02020014210843d086e36546c78d91033e022407590c6800b364447e80eb005a0014149856908ee00dc6bc807d0202067c21390c7010a1aac6bd8d81023207ba002c145202e1b0422d8ce5000a36040398d851b260f3405b8d8a80e70094008807304f244dc3ff81131b21001622d8ce5028a405c36086e520da0ed403e8173000a36140588072800b0ed403e800500e905ce2778005800a07fa0a2c0371af205140a5c19f11f9051601b8d790202052a039c0371af2017c03e810100e609ec13b8d891b060674043871b035242c2039c0371af201f40808021004a004406d80fb01ba03f46c88ce51afa055c0c881451e2e405c00086c100de01ca08bc7b91b01044e2118d991b1e160c14881b4816f0b846cb4049858a07fa01bc07d020200b40898115022e35ec0428049016e00dc6cc827d05120a0c1438d851b12360c6c0829505f201840b98d8d094e36540d38d8f1d2a10b48414173809200dc6cc82871b020a0c6c181d100fa05cc4b5915282e7012401b8d99050e360403081131af60a246c482831b060be40e8827d1b0a0a5405b80d9010a01f4080802d0e1e433c85a90872162091c0b9842b0b52066a01bc049006e361413b82791b0636040e7870f040a15a47ca4205839e1c3c02480371b0a09e46c082771b06074443c8049006e361413c8d81022635ec13d8d8904ee360c17c81150b9240a42798d951b2e1a142b68c04839f044c6bd8049006e361413d8d8904ee360c17c82791b02074405b80d900fa040401690b5210e091c0b985a90b56066e26584051b1d00de01b818f90ea363201bc03719ca01740898d7b052a02dc042807d08661b5c39982950796365a01bc1131af6012401b8d81050a362413f8d8305f20a540e7821b1afd00de14a888f1b2a10d405b8061022635ec042807d05d9004e0098036820f0e4c6cb40b7822635ec0cd82fa8093044c6bd82d91b1a01240cd8906809300940108011020e036c0c78d7d1c56092c6cc85a71b0a10a406e80491b1202dc6c081131af602141718780831f092c6cc829f022635ec0c782e30496366401280210022041c06d80dd016e3604030808500fa00ac36b8799040a247418942e38496366405b899b1b0108160898d7b031e02dc6c0824b1b321a0c4cd80b71b02044c6bd808500fa00940108011020e036c06e8049040a362216cc24b1b3200940108011020e036c06e80b71b02044c6bd808500fa15cc21982d91afa063c1ce82e28027004c1d343139b0611242ee42d981ba0cf471582c7926237dc672424b802201246c4824b029a0c8a102c205057e0c8a125c0250042004408380db01ba01246c480b71b0201840898d7b010a045c08a807d005a1a0c34886950c8636540cd824b1b1e10b426786d50f2e13ea125c5b709e9041e05b8d810352041c6c181d10842044c6bd808500fa092c6c6843d087e36546cc819b13363762125cd91016e36040d481071b06108403081131af6021403e824b1b32110421d8d951b1e066c4b991468497074421081131af601f400d80370ae61c5c48e876f03360b1c6ca83410872363a083c0491b12041c6c382d31115041e21080b71b0201840898d7b010a01f400d86d721621b6483690ad0eea041c6cc824b086e36346c8857305b20b1e21080c707461f441da807f19c9092e0898d7b010a01f421080b71b02018436c8775020e00ac163824a85f7223c6ca42c79b1e3664210808500fa018436c8775216242b436b87990b521f3416384cf1b2a10f46c68d910ae60d042eb83a308a20fba163c421005a006c1f983f106820cfc2038d8d1b160e3c160c3cd1b25041e210802b087e110421d8d8d1b2a363c2678341020d012605b8d8100c2044c6bd808500fa0404015819905f606a41b6908f0092108421f844108761b646c68d951b1e1dd42678e9506820be419d83f280930db484782fb0352044c6bd80b71b02045c08a802b009215a42238d8d058e0b046c142c7833201f4080802d03a20be448e8f9502e610ac38784cb1b1e42d420285a9048d0b0612585b9228101261b6908f05f606a40898d7b033202dc6c08117022a0404016802b07a612ac0248d8f08be092c8068d83099636a2024c02d05f612ac0d481131af6066405b8d81022a045c1e9836d0eae423c080802b1986012412586051b061a0c34782f90626190c0b982c705821342024c0610b5212a432185b9009112ae17d81a9022635ec042807d033202dc6c08061005a045408b83d30db21dd41b6908f020200ac6ca84f71b1e133c74a82f91b06092c2dc85a90c860fcc1a084ab1b1913de6bd845f09eb1384202445f80c216a42dd80498092360a1e9c3d31b2a10c42168d8d1b1e069e0d3884286db06a40898d7b033202dc6c08061010a01f436a836d1b2a0f4e6c88425094e36321b6c4271b210bee0d482fa867716a41258d8285f736640898d7b033202dc6c08061010a01f414f82eda16242b443a8d8d0ae60b8e4b883a6853f04540898435086636548148d8c816f1edc05b41fd8866117467283bf215e15ac6cb40b7822e04540158215016e))))) (q (q (q (ReplayFast.packedGroup 6 0x365c01483c901b603b401f8d8d116636640808441087608546ca8d8f057e04644c081c310b6000c3b786c5016903b66cb80ed07623632076c5690096339402f88b31b3210ec2f78d8f224e1db43998a8f0bfa360a075c1a3033e35e202fc05f1b0902d61df896280bf017c6cb40739a5635f202fc11700be00a4008856d0ade36646c6827d214d017e0258ce500e601a4035805f1b0236341e08d87044635fc0e6803900ea1aec3b3908922a602ec1d24073816a3664014804b002203ac0898d810b1603b489e80db1b0601cc13d80871f2a36248678d93093613c47488d94822703ac014804b19ca004489b83b11b1a085c6bf805f022503ae07581168227012c67283c10072108418340eb816a36640258ce5002209cc076913d1b0601cc7ca90890d76044c6c6843301d5044e0258ce51b76012c67280750076362c6c98349079a0a4a076c2730096339421081a901d636346c88609031a07446c18e65039a35fa075c3c1061902d6014804b19ca004413e8d9101b603ac210843f087611046c68d8f1b2a449c044876d215a41b418780391afe085c6c08e911f2a12d46c440b380620d241a88d8b1b1e0f0c413404b9296012c6c84061858a334a025c1131b2e012c6bc8145031e099421283bd0ade25043bf90ad219e0e6a025c265052a365c19e8d7d0322012c6c68425077a286a025c33d1afa064413280611b2e183c14a804b1b2602cc36b87330fea36246c3824d044e36640768d7e8167109c137404b9b2602246c7843706a202146bd80871b0602d419e8d7d0322099414a8d970052019400283d10936355480e84970ad2012c35582071afe0afc6c480b3034d052e24d8d8c828b0cf46be851d05f5046e0ca8d7c8203366421d8d8f088236544b983410112018c075842103b6360c1319085023206da01fcd850c1e0a5421f84371b32363c08081d303b635fc01f8d82820310dc6c7843d1b2a10fc6cc8295000a085408c83110792040208cc19f03421ff2080c05d011209a42108d3111ce394c01983492029039e29e8564816302246c7407d9cf235ea039cce500bf039c6be82951b0a0cdc6c34037802201a436187330052036c89b82871b0a366414a83ca8027369c6c04005800a363405c8d910352004c6c080051b1a00dc6bc807d00be35f40c8810680bf00146c680131b0224c4012802100be36640588d951ce6361419e8ce512d623aa02fcd91000a36340098d810ae606a401b8d7900fa01cc0c88d7d067a0b1a009c01304fe360c043807d04f2361414a80371af2017c1428d89033a42c48508101023235f46ed87db153e08846724119802603140588d950a4a364a009c0131af6046c08c80371af201f4080802b035205146cc81ab0296085415f90c7033a2a446c441459b2205146728005114236320a2c00508ba3632058c1451b0202c414a87308163004c6bd84e90162066c15f802b028a36041428215023604640d581a71b06021c6cc80371af2067c0028d8d00fa07f46c841a79bde13e20cdc1451b0202c414280371af2067c0028d8d002635ec08d811900fa040401588550dce1dbc0d490c7010e02240068d831b1e0e9c2b485fd042a16f416f8642816306a46c4819b000a363408080371af202c442a86e70ede42840a28d81033e004c6bd811900be01f401590c7132200346c183a704fe15a46688214833702c40028d8d020200dc6bc88550dce1dbc0a28d81033e01f410e819b1b0a0e8414a800d218d02c60a28d81006e35e40cf80051b1a01f415f87b91b0a361c14a82210432066c6728d7f007201d436280b111ce1dbc2b48828833708846cb83c119c905160d48144829700ac04380890eb2360a0a2c0371af2067c0028d8d00fa041e4b58073873a26641d3401380e6004c6cc80371af202140028d8d00fa0084012801104fa06a408380db01f603f46728d7d1b22055c2128f7e820f004c6cc80371af2065c04280051b1a017c03e842108761b646c78d910ede0d044b983a080e700dc6bc80731b02041c6c382c5064a3622083c0051b1a02e46c28295020d004e0d480051b1a10cc0398d810ae600dc6bc8197010a017c03e86d70db241b43b7801280e706a40af8073028a00dc6bc8197010a00146c6807d029636646c382211b2e33942b591188297021401b8d79032e01f40af8073028a04040158287222a08520a2c0051b1a00dc01584331b320a1c10a82b1244501ce0398d96820f00dc6bc8085032e040403e90c680e700146c680b9035215a401b8d79032e02140028d8d00fa361c110911919c9001601b8d7900be01f40398107000a36042c18d991b2e05146bd8085032e06a438441458232046c0f74005806e35e40a580371af200141628d891b0e05140a3c32b1b09051601b8d79000a361c1628d89028a3394039856900fa040414a832d1afa055c84881f0828b001401b8d79028a044c0398107006e35e419e8d7d0322364407585691b0e08a41138d851afe365c22b824d010a36646bd857f0af240d20a2cd89058a044e1018d80820f270c05bcd91084e3652039cd9111fa03ac0168073052600dc6bc819f084e02dc22d8ce4816f00b40398293076a00dc6bc807d020202dc0a38ddb202e000424040b7805a01cc14983b5000a0afc01b8d791b26055c1e68d871afa362c01d80b11b020b1444640b180fa) (q (ReplayFast.packedGroup 6 0x1f42d2865300ee142434d832103622e0c1d684bf095d01f6795894480ef17dc2fc85a50052191428180db14c218ac03e84bf00ed01f6315852d01f2468c03bc9d51822495c52840759902497c61040738ca2194c2f68ba91d023202038c5d9190501be0378127025228ca037ca65024a2ce2030c091087239aa02fca89024a2dc2025ce5f1c42055469e404996c616645b5403f854e07ac866823b1a66060415d403b854a1faa01cc46b1eb500de3188531070a1fb415a849080670dec2494013854a3e0c3704011847638da007c3fb0b8900363248ed8801718fc31b82e68013173c3e74007851239d2002c77118761e6c62240038592180c21d85c4800300046c087b90096001400140019b0e00041388d8904ca051a002c001006e03f46c282671b12098c6c182691b3209946c080bb009633940028a630d75001601b80fd1b0a00146c6800104ca36044b389f0800b00041338d8904c6360c1348d9904ca360448f8402800703fc01b40018002364405c8d8d084e23f2000c009000e35e40258ce5001a00040038d79032e35ec00480051cf1000600480011b02003c0058d85000e35e401b80dd0096339402e905d0066000c01d80391e2e362c6bf82bf007d003e002808500f90006004804b19ca001c6bc8001001b361c0ab832d1af9000600480071af200dc06e804b19ca017466180010d761b0400887051afa064442c875d010a3532000c03701ba012c6728071001e00040064011865a361a007c037000e35e40c88d7d1c56067c6ca80dd0096339403b8931015d00360068d85000e35e40258fa319c9003650b80088017001c6bc803701fa35f40c880dd0096339402e8fa08013001c6bc803701ba012c6728d89033a00246c280fd1afa055c0098731001300dc06e804b19ca01740038d791b12067400490b1219e42840058d81058a012400786fe801700340038d791b1206740258ce500ba00dc06e80090eba1aec0058d8b002200cc01c8d7f007f074c01b80c5018202fc0258ce5000a08542b480311a0a0d246c78d8d1bae365a008c00d000e35e46c4819d0096339402e803701ba00243ae86bb000a004482e8d2b1afa017c715400b8096339401d803e801300346c480071af200dc0608005010e0224000800b1b06363c0048d7f03aa242c6c5803f0d76422402488a51b0100fe01b80dd009633940028011022601c47158072801300dc0048d7d1c56012c672800101ba365c30783c90e4500260258ce50012001c6bc803701ba055c1a1400d9b12003401f8d8080bf012c672803701ba01bc03a403f807e02146bd8005002205da01fc2bf000e35e40ce803701ba012c672805d0eba42c435d90a100be00fc0898d8a80bf001c6bc80370096339400280111c5635f41a981771af500fe0038d79033a012c672803701ba030405f80051b0e0b3416b803f1afe00e403788e6807f074c4c5400d800e35e46c4819d006e03740258ce51b4e012c6728037000e35e40ab8d7d1b2607e46c4819d01ba031406080bf000a004433687ef040e0bbc6bd85690c82414c006849b09be366c1a883b5241e00cc4738d1d118900360258ce5006e38ac00380dd1b1a33541df803f09ba02c2003c007022e00dc00380fd1afa36440258ce51b26127c24e8d8d1b2a10940ca806104e2361c0d28d88800f063c00386bb1b0a017c6c082651b2625ac24e800d1b29001e002801102a2361402f8d81057e0bec132804b19ca00dc2188061032a35f47158931016a05cc00384430e2d018601b80dd020d017e00280110f6e0542006c4310ece00dc06e804b19ca01741d283a7077e0034715811b0eb900de0598d8d006e017c21e80eb1b29017e02f8d89006e02dc0598d8d00d6012c672801101da35e40cb819f1af6365404686cb015a366202fc037016604046c640379b2202dc0598d8d00d6017c01b8d8104ca012c6728295000a00440a28d830232362c01d83c50226239c35d8089001642246c781ff086e0afc6ff80611b1104660a28d83011e364405b80b31b1a01ac02f80371b0209940258ce5052a01740088349023242c40448d8f086e37fc06d8d89050636646ac80371b02266c36d4119828a360c0478d9101663634035805f002204640a582931bfe036c6c482831ab1052e0258ce500ba017c14a80371b0209940598d8d086e363c21e8d951d261cb46c8843f1b9e36620a2cd91016e02cc6c6805f006e3604132804b19ca0a5402e8087123a42c42b490cb0226362c1a481191e062b0c6cc4119809633946c890cb0226362c05982c11b19044e01d83c512c504060ce81a1122902b60568d96816f364c05b80b3029503b60c780b39b22017c01b8d8104ca012c6728295077e10944b5830c807f017489a403780be0a2c0258ce5007e0a1c6cc8d91006e229c6c64037816600fc02f8d9104fe360c1308295009633946cb83c901da083c6bf8d55006d02ce01f82871b32017c6c8860d085209fc6c18087050a362413080cb00d20a540258ce5076a03b46bf81d3126e36346cb88fd0096339402e80050342176c3ae80330ef602ca076c03904a20a3c03a403783a6017c0258ce5007e09fc6c182871b3203640658069000a363c2d5803705c2362c02c803106920d3c6c685c7078215ac1078c38807f00fc6c840eb81d6361a01fc06900be0a2c0258ce50022) (ReplayFast.packedGroup 6 0x6c60438263216106ae0d881aa86db0d9c3d88da086a7191c34040538836014c20c434f8a9607821a1c1e310450d066d98a4e867f0a9c8f3433d9dfe22b219dd1a116f90cb609482d6865719941a4827105250c4e3228d0686230df4377430f8c8a19ca186d20f0062152c6e6430788760ffa17dc11f10da0b1a160c16505810bb62ac884714d2049459e42e9829a0472171d2251b5d0b862f8824285bf032c907866d21162102147c2df051e268a16fc125024e2bfa16cc5a51ed10b5e79b88ac859b118c7ec42c7858e43ec093812516750b1e4f7898f025a26ca162cbf50b322fca02fc05f14210b0622590de856b427c8fc429f854e46aa14acdb323422dea148c63f056246ba147c28f149204a44c3428f825a04944e4428588e614345fd8665025e12c210ac0d119f902f605e8215050e203a13fc4730a1a2fec332869b214a06b4379427b9b3609e624e812f0e3107c670681f084ef11cc286926117f6199438e812f096e366c2f690c284e7178493042718a2a38b209ac3bd026903b603280ec84df1a5471a42698a863c4a132c6690a89098625d8cca82df19940b7425388d639a2031c063088909361589218848f192c7ea422383321b7210ec31b2371080e322864b169107fe02a904083e304cc09b80571ac907be1b38cf083ab143465590c30e39073681d84550f3e3bdc8d3851e8173173c77b4049946201245a881ef16d6075459b864901722ca4229821d1a1102e605c8b6f00922d440f78b6b03e21e7c3f081ff09d2368c57a81cd16da26bc0dd852308aa44020ffc1f10f3e01245a8904b135d07c60ea8ff7166d07560f881ff03aa0e148b686af16d907fe0f78b6b00922d440f886a9163211540ff41cd8ca607320f8c04916a207bc5b58b2908a607c40ffc79f043a148a0f8c04916a22dac5948453207619145b684bd19c502e605c8b6d044607c205cc1ef16d6080c0248b5103de2dac4d781f10f3e1e8c3ce86b31fba088c5b681ff01662ca412386f700922d440dd80b90d0e2d14274871902be07540c2811f024e352459b41ff83de2dac0ff910084471abc3cf41f180922d444d781bb03de2dac291845508a62c6459486a9166e3ce45b6864f03e207320f7c223049a07bc5b78af50cae206a0f7c24d05e607ba126cccf0bd2230c46088690235092e328881a848f0bcc32b8af48447344c5b6421d837626ba0fec15f09c9073682d90670ce22c640fe8b62809301240e641d5a38a2d6a0e1c20d042217fa069c1651d99012606981c301a613a40ea8b6b23624614024859f16b62c1c4618fff06060c2457a866b04220bc4730420f88821802103c59f23610816108875283ff166c0ff42038b9e07fe68a8b6283fb167c8288b5a81a7034c3888b3681a7149c0ea8b6b01a62dbc26084bf16da2c64327905b03e31f8c324903e81a70dbc0f8836f03aa2dac0fe852b097e0d1c7e98a6116322cdc2288b29040604640ff8b630f12034a101c8c11186493a0ffc43b07ea2d14380810283fb0dbc0fe8af50cce1a5c2e481d516d612fc8c28e390ced07f60ea8b6b06de3f4c2e48fdb0fce1acc25f91850c21001e1a380071fa507e621d8fd283e313045b641efa1aa2db20eac1d503de2db20eac1d50982149a0f7d0d5118623040f781d50a5507be0e381c522fd076e1ad88f483ab18642e48e0716da1914274850322f62dba0e7c3851a0107367038b6c8387140c5b741b783d6378a0dacf351b96094c7a841b1836232d42ea8cba836317342e78cb2835732e465f85cb197906a67638e6302ae350a0d3c0991fd2097a0d2c5ed0485068e32386491825067e08a82b2833b17142df82830c05044e2448112826312cc085813083370a9c15d4197a2363a320cac6490e5d002632480088323114c30b418f86061a720c6c50d02e711cc3e441518c961f4c34087af0e7e46a42ab414b8c963c9a0a3c5a10b3e31220a2cc0d18320d8c625411ba4923c742f541198cc6141c2fb8696822f0df42b3411380ae41e41c841078d1a041c093812d1359041e4f58125166903d607a80a88203482c81c40fd8bc2343a076c0f9100903ae331869a81bb08ec8c540bf822241da05dc5af1dda0bf205cc4ed1b6d001600289330172168c2ce8ca8817324cc657854f126647da05bc02f0492093c141851a816b167c82c40b388a61842058c5e10d3102be17882e8815b494c8a1871f11ba4652039c5e5089901c603980710ca62e943288c8122f231fc8388c1d00ef168c7b440758c561cba039c07300e23f4a039c0710c9e321432786511922194c5d790710c9e01dc64586291852168c422836500e601d203bc64f0ca62ebc3289179192101ce2358c5e80e31944329864f0c9a01c44a88c85175e32444a980730bbe325c03b853b1cce340402c821103e615147a0407d9ed63ccc17c8ea280ef193c5a58c8b0c9e254c3288c910ca62ebc4a8864d0422151403b85a318520eb425f820b0b1a42e4922803080ef193c316881f15b101ce3278c9b169619446488653175e18b4108807313ee19dc3f087370572047c094886d18bd01d61ad8365245e317a039c64f0ca23244326859f0b4a322c8cc8c2880e33da403986510c5a191403a80710bce3204646834706062fac7528ad480eb1944329864d0b3e169403a8077183a2e9463f83ad04223c9203bc64d0b3e))) (q (q (ReplayFast.packedGroup 6 0x102621e840f081610246e1440f9eda103c6e2443d9b8e3df42068f6e88630c64040830a88473fd4832869c845b108c58e41838462060c116442d94c20342211c1eb157d046e0b7811a861f0a6c1874411838e14ba1f7ca5b1ec229621f5c0f70151005e00b83ee813b005c04e430d802e0c320ffc01703fd0b7e00b82de8523005c1484007802e001a030c01700c102fe00b80be87d3005c3454073802e01ca08dc01702350f2e00b898a86ab005c485433d802e4872196c0170e3d0c3e00b914a8617005c92442ff802e17aa056c01701590b3600b920e8577005c3af4299802e237213dc0170d95068e00b829881b7005c06d4031802e00c20bbc0171fad05162a491b481a30514068850d1be20526332827b050905160a28f2f05ee0512020c04109c5051615d80d1059a05140a4850d157e11cc0c684df18860f7c11d8f2282d7057c5fd414981a2143415d814901a2051416681a323c62e3433381770c5a11cc0c68bfb09be31040af83df01be1fc42e4874502d505de0a48d9f163505268f982cc828b0b340d1814518323d8460d4145859a05dc0a48c45028a0bf62bb86b0829303440d18149181e04e461687c505af0f7c09d417782ee31142ec881a82ef0b340d18f6101a213fc0d18c0f0272106c81f8c3d0f4e01ac6218db9085a05da166c0d1186a2c548b9818f170d0aee5e98afd0296271a131c319102e0c3c5ed418f8a1a368a0a4c1a31ec103467a18017029203445e9891318262ad40b7811b0542187c2e485e100da305a068c1490346034460f8c27207e1f8c6f68c210bce343c7ed8b8281a3068c16680d103460524166846305ae098c0c78463055a194c75485512259098e50c839b144d063e8e2818f01a61f842f084e91bda0aea068cc35157e2c7406881eb04c50b5e58a880905ad0b365ea8a47059a2bf20c7c18f09a6034a0c7d03f01a61f8c2748ded1be22e2461c8535031d0aee6f886970cce2e2213cc4a31a3908e669987250a7101a681f82390fc613a46f6806884c70cf40cd41499e8605220b4c1eb02a105260a48c191826306c587859f23ea2ad20a4c149000a198c0b48c2717be30d423182b504c62e3c55f81eb14b6034417e816503360c0c39a8ef90d35098e33183191b460bc4140416982d209e42cf82b504c63092140d269094e081213ccb15054e0504529416997b2167c5ee4149834605240b48279184e31142318b1d054e2afc0f582ff05020aec5c781eb06060bf217fc64d0cc630f4299906e85030a0434c42fd94b603440b2819b207a33aa15dc2a71a1e0a060f5881f1bc6310c2f68c3c84f3068c0a481691ec2309458d8463204e2e346d184e9157a29640f58165025a13547f2819a84c70cb44ee416997ba47cc5ef41498346307c5ec8c351866118c48d89190fa61f643598789029230c475486290ca62e1c6d18d0f0a0613a42e48c2b001a3fec77b86131dbe22b422c83eb07d2098c11f912d008605a20a4d027170e343c2f68148842b2e342cf8b8e83f73fec2748dee82cf0a040ef816719e9030636380c10dd5063e15686530f5905ae0c782fe82d305a40b5907e82ef1f4c06f87770c1210420b3c63906aa0f2c3fd4149a2ce30ba0a1c739057502ae055887b00a2039a09ccc1b23de30d2081ca2703d6294a075c01702cd03468cb8c1a819f13fc34b40c18a922562035c5ed1bdd01a66f88bda80cf0fec3e484e308f205da032c6650a1a498414282790bda366a011c66301d61a5c18185c905fa18c42d740219de6416a00bc01705ee0f8c00bc023002e008409980c1014a01a44248871119204940008099124e248c354893900ca0bc48dd88f280cb033c060806700ca34fc0a184bf039101a6034882501a2052403540d180d22064218882c80d341ec03481fb102222a403a8d0b0cea233c45a88ae80d3005c010813300d221b410a84bb0f16217a034c8111f89008e00b80210266008c4498877102a2144092888300d212ec6d2888880d712ec10a406980ce019469f83370fa9016e1c0897c804701a4011806b00ca008400b843d231e0bc444c865320721f843ef87e90f0a3f743d28e4b097620644548139097e20dc06884230ca6202c035806700ca016c081847b115e118445a84b7119e13a43c386870a42147c185858f158620ea21ec069004610f40358065231e0bc41ee881d097644a446f443d9c9a01a601188c9231e0bc447982a5109201ac03283dd097646ac49c4023a31e248c0348065045e008c17888d70856228a1b6c12706d910ce26583fe886320446d2442d87be013a215c1e3216510a639f8812884b1ce44694149898a03846ba839706b6052441f442386b60f6220dc6471dd1100e3d487b30e8a1cac39f803e87eb0a740024135826a35bc6b38fbc87e716fc2e282831a3904d643181351ab90fc61f88bd108a62f721f8c44f08aa2f8a1f7c10f090e07fa0e9c54103a61582190c3211e39046e08d924901350f4e304860f1ecd0f460b286cc81e30f446e380f11b7d0f4607180e51e990f2e26d843906a902768d98f40807b00f40c0809c85c314f4170819c813f14dc2e5809e874f384c9158564874b492c5ae43a396e6431463e43a186b24194173439d881216b2171c2e3200d0e6e0f58822872700147c6439180de263409689b086f73f343058f6286df2b8c572859315bd) (ReplayFast.packedGroup 6 0x37342088a6108d60cb40a6845b091204740af866705ba0e1419583a909d20d2432287f10e8a0b1403843498cce0bbc1068442858b0c0c23283f1058901c6322881b0fb2413c315879309aa01c216ec50d1b35060e09d8e5924c1027602c849704ca199c0148471013a0d1c281832b1ff2060c0f98493079611d416d8cd483073fe4223818311fe33520c1c2d305ba060a04ec47106b6016424b82650cde00a420884c906ee07d40f9855d013a0b341a484a286ef19bc264835b00b20ddc2b0853f0959128e65584a2895b19bc2648059069a099433388ff095a04ec251437786ee111c23cc47708b51046208826488e301641cd856684cb016423c839704c90f6e1c084c508e109961ed887f00b20994240c4810b32461a240cb1b0b3a2d92238c0290ace11c424543db890216942cc847900b209941cb83da895734442b3847188de11c4249449784ca0162240c05910fe0994897849688f312040f1805904ca11e2240c05904ca1202254cb2b00920f9c5a3434d8cda00a429e86e10dde121c8a1849306aa0d341f944a3894616642d28c21225a3052251c4a3184a44b460c44a38b3a31d48968c8e892f342c65b42658a76084413292090052399c249d14303ea00c223cc81b1a1611e219ec4bf234507fe0ff8029228605dc91c833c88af0cd429541ff80360e240ff8456867b00a429d833c83ff48e4014855f0c7a18dc0ff448d88b604ca243c53d241112062b3835b1a16206c31586510d6231da23fc65500b111ee196855e88f3204c31686510e7e0adc5b4445f9a16091c59e445d879e086c792445b8cda490a22cc3490abd115e01485670ac20e24196444d80620cb4225c3770abd111e01482bb8ace0ddc15d42e38a7e0b8a222c181044510460148321864205bc0d1862087b7342c61f405990fe01621d4c46b096d0e963768439073d077e0ef85c2873f11b435a428184623912070c25301c108c671e848c81c30e3c07041ff83fe1242058c3df0e39016605880590b3e16545038a7f0f1647f2058c0590b4619bc32282310ba202c2118c2f1073e0a04118439f873e18f410883ad0c7600a492290b907d10bae20880da85030c646d1849d040908be6d184411a1d083e1f390ee80b301641408a7914023a04658864f074a2ff202cc28100b21664740844484170b34175813280b301642d2866f0895016614084bf00b20eb425f83470a06418c25782dd245901661d6866d005208441d4839f20e2082c2a1924520c600c4107807b04fa0f6c02c822e887b071c178829b067109be8948c6e8427084c9164231842209943358029073e0eb4838863f0a86151c005826f1ba63fe480a807b04620f2c1ec439b83c6091a19fcb4d14de1e2c4fc4281873629e42cc8a7504221694529833f14ee0bc41408a7d0b9a0e7c00583031fc10e6e21e839b0c8a16644bc903f20662d6437a812513fd10f61788281087a342c600443d8c8a40ec3f0843d0e422d8221ec645207e40cc37a81251a162812140c66b06320a046d1433f8cde0cfc002843d088e1694225cd0b01611126166809c888f19ac2a182110b1217249168f5d186632c43818fe109d213b41818c8708e61f24178820518aa127c2278f84887b30ac2d28ca0867f0cfc21e836b0b3211166858cac887b342c658439f84220e7a1b5c2110a860e7a19fc36b1a1e17b41cd859912f20cfc5ac442d823e47821b5cd0f0bda10b42cc8c6d06d62d62216ca7918de43145ae439b849632a2134c26906b2417a1b5c9891b490ad623a83e8819306ec064428788a623d2131c54301e5040e436811f020508b6231847f0de908562ef8cce83fb13a4388414789720382081cac7030903f672680451a162e42068c7f106123f743a2878709d233ac0af86ec8183034406080fd22e60ad207ec0d1018245cc58a40d1a36201145c880b1204d030610a8b868163011461b8147188d01b62f785f101b501a674f824e80cb178406080b0808b034433e8045186a0a1c0688bdf157e296c58e822d054e019462185350476333c2e48eef238605943df8c2708da44e2032c9250bc2475c08d4045887a1914143842d008a019407e8da300da1fc43e9903f0e8a1ca4819806902061434588803f1845040e6d1850d156d01b61438319102e03f452b8a1914aa040c2ca86511fd90196022843d0c8a034413187f10e8a0dac156806d22aa2c442368065009214d411d8cc106020f7c0fe436b97062ba454e846d2391098e5bb917315f901a63228bd7138e06ec034406da2e62a32022c43d0c8a0a1c131839b01fa0c646d18d0f102e13a42e4806d02ca1fc43e980d30f1a1d143d7862f0c66135c1808089008a3bbc0248c3903d636d2022c62f11022aec55c823f0f221654330836b008a155a036c2871a1e172407e8a1900da295a1cdc263087a1914143844502ca0e6c3f8874519d60c0c40b8659162e455455c439b95d20e6c54e4445887a28e450c9155144d098e21e828704c610f45bb8afd22aa2aaa21ecb15087a294a207c6650d6d059e11d91c28183059c060428781a219f41438c4514b2103c58d428787de191c14386810e7e47cc4ef8b1d024a08b415e44439bf21a621f7ca5307de30d221ec78b13ad0a1e1438a52881f1e2c4ee43ef93ae1e2c58a42878c8e0fba0a4c50d029101fe062828700fe08ba205c51501b5)) (q (ReplayFast.packedGroup 6 0x34a2001c0030b810a0e141824882af3b946b981571cfd0f267d88fad07923542260c56d1abd0efe2d58fce85fb031406a81c8826b0bf409a42dd85ba0efa0d3c1a71f9e3d943068fca877f35047c483bf1ef112d611d8ad0889f113c62c44b384fa17fa257cf7b1e2215bc7c943af83560eba256c455212912ae32487d30d621ebc317855489530e042554497859a3732247cfb9070a485c20f8051014a031c238c405205911be03a8ea888bf14c4821445d83c6097222dc1e3091d112e08e91b088170e1467443e988da488437643d3846e38da079c53b01e50e4604c8dc880df0e4403789ec875f0b247c742db8cd211ac25c82da874b145c20542e3870a159a072c53b05c5030633780c0807b039401e42718cca09c21cfc53f08950dd6237837482c302140b040758c4601d21cdc64522e900ee329803a86f726f40928a3e86ef3dc47bc83b71f1104f61cf840101ae04f41d243579d7611cc1f442c5823a3da2125c11d1d51069e1e9837a834713a40e0411d834e047402c824b0b32068a08ec11d058a0ddc0d380590496167c7268af08657125c2cc8e76834f0e6c195859f0b32069c162811d00b20f6c1ab439b823a0ebc0d34377867a19a48ef845d1ccd0b16162824b0b320164322903b0fc20e6c7ed8af2858b0b141258599023a01641cd83770d520e0422d84711481116e1c0845f19d2047c3c58cef137d0dde1cd837704950e6e02c811d02620b16125859900b2069c0d1824b034e167c08e8059058a41441cd42c58496069c02c82c51c9a191402c8aef15d647340dd89a087372ccc75c8af0834f092c2cc8059034e39345d09129137d069e8b980590736069c51d439b87360d6c02c878b094626ea1cdc39b08b5129602c8fdb15ed128e0968d3a8497016443f824b065745cc43f80590655125e53f859514f1117e32284710fb229045d98b9515462f0c5d4877908bd120608f8ce886ef167c2cc837688bf0f9c8b8439b873645ba22dc45f08b511fe02c8bbd0b2a2f12238c6450d020a9439f90dd056d116e02c887f0c8a40ec3f08fdb15ee116c5d144658376148a22fc59f00b239345cf8af1218a28fa22dd0c51485111e02c8ba30b3e2e7a208c4bb19990fc6329865117750f3625883cd096d0bfe78e82ff01350fb62318efc879701645e08595178d0ebe02c81318cd20eb425d846b02624782162ce4d1449069e5129129130904760d3811d00b20b120d3c1a7023b04741d7859d00b2068a1d7c11d1c9a167402c8a410f1626fa1bbc05906af45cc5dd429180b22e242cc8b8c83fb3b2c76f41a79c9a047402c912f1711068e7268af2823b393408e81a300b219bc0d380c1039e19145c58a9d171a28e45bf903b0fb2200c37d877905222e140fe8a61172107f60fe8cf685230264229857511ea0f7c1f3835b170633a423684e5023e057c0c441a78522476c0d1811d039e399c0f180590c8a069c32287f10d021d1439f90f700922a3458f801115f9069e54e8a3916fe43a40d340e190da454407042918346016407e41a380b2169414881a30693206c196c5d923fd0cae4e0878b1485076e22781da8347068c08e853b22b60a442d28059065a0cac56d8bb5194a313c5fa8b1313f629c411d894901321cec6a2872902be059412e8c8303c611b41ab432b8c8a40ec3f8879f0e8a1eec195917300922a645958b09228a08ec2748022865b191481d87f10f3e1d14196832b17690cb632287f10e8a45cc0248a99161200445b9432b97922a9457b8a43172e2dec866914502be059427486ed17550c7e282871085fb0fb47448d4b0786355a16ecd391a7a0f047ba4291823a0b741488d012472399c014853b0cd2005c43642dd9c9a0a4408e8d0106b614ec8ad91db00b2342c3228b9b177229148ae8aa885b721b407083af02610a468ed80590b4607fe72681d59a162f0208ec11d03aa01645c08645161e255414841d5823a07fc2d2805917462ce42158290823b075402c811d0589075608e805903fe1694125411d823a075412342c59c9a2ba20eac1e303a90a46733811c84cb04dc0004261868e140c742830a8497393457b41d583aa45ba0ffc11d23b6399c0ff81e308bd07fe08e8d0103ab0d6c17e411d823a01140d1c5a50b4601640d18e4d1779068e08e802902de179c6f885170346187208ec0591a16453402c85a31c9a2e42080d173177901c640780a10be60ffa02cc26500b21914038810103fe0d34208811d070212ec13086a903aa157c08f804905ba14c46608681152e1cfc2cc8aaf04762c2208ec4110521040603880590052125c208810103e6120408e855d24120a6208ec02904ca104424b805900e2040424081f303ea0474125814d05b600c419691b284970b1413280590822125c1a680710abe14c412583df02760b7602484a90b322c9c1f38b42858b099402c8411092e0d340388481023a0c7c2af863d0a7e0b74162424b80921914660824b152d04060388059092e159c1ad86450fb240ec40d87890fc219440808b348523125c0388480813b1294177407184ca0c64014805900e20a44014805900e2099404e8411069a11c41c18373059a0d2216ec50d201a1062162c6670d2e154c66a411d80520474148c14d0159047633380290ace07cc1489240813b11fc038c49700b20d341328471013a00a41c48379059a) (ReplayFast.packedGroup 6 0x485421f8cb8889b450c91d844c86ab450c370848724220d5437744478a7a000a21fc5371dbd10a666f87cc870f0fe40188493070e039a1ffc53b22f20844916843f049a0914187424d842214ec335824d245a19e422c849287af147c6d89008879707dc4be9130871b0e3427243a38df2062a122c317029e0912196ca21024a2672039c29d065a10f4039861e86ff05945a4437b93de31a40dd8a6686eb45441ba40ff95ba26740dd8a2081ab035c06a80a38c06077c1ff802f0a921392036c06d0b2101e603c80a301fd02fe05f886d04a60d24099434f818e0fdc02941d9855e08240ec8e9f069d02fe05f84d086930ac4085834886e32dc42c98b6686db1354653844f18890d261089116867f0e946d142e988ee0ba2196c1c5125d098e1bf83d6833b06742df42618a2217dc6f7422182ca3af2070cf6901c204743538269044103867b485a301c2153c1318260844316542cf82211789098e35480fc84c33da408e85950b3e3954196887f074508862ca859f23fa4554570410189de0982070c54f01c2040411085950b3e00ec0f18349067e0474322903f1f5640cc15b90f70546098c22343498852047410a866f057a43dc092884c867f191469a8bc4820308842d1811d02020194022848323f9040611085950b3e04746858100867b22742ef8543042e480218fc7f902650b6e670897c81c3038416d831f0b3e165408e803b03c60cb4032882314990cb6541821515150c7e16d845b00750b6e0708a3705b6167c0328a3285b7409c51242218076078c2b840e18c9e00ec0f180e1023a43ac7f787e10a6a3a9c02440e1a406167c01d81e321c219140708d351482085452140e1945e085451940c987be08dc2e2403b8a72110411080e100760b6c8ed88130e7e14b4322903b10361e7c316865301920dec80742eb87e23aa216dc0e10882088401d864505b6016417883191a1e172478e82eb20761f2c8b3857a85d70a7419c8869039103260648b2485b7110411083f110350196032811c83df14cc0f74273a2ce2d3a110c03b08823da408e85a300ca011424185950b3e493423f910715c100ee220803b044201640ff426f80b209ca110c441007646c453e844116c21e2c50240c9945a0cfc06489aa83df07ac278403b9ed2047402c859f0b2a342c08081ef179a2a2c01d8a1283df047422082150796282c01d8a8282032dcc10a8b6881c3040474081ef02020bc42208221017e0382110c059044107be0f7810105e209bc05fc4c50cda051c18f8253117a0dc4099802b004a042c05f82df0a020baa137c1ef0882038625c80e083df0404740810100b211bc0f74221a3620db20f7d1b1167a2cbc51b81ef1369040643f8441065a040425c88bd05b6047c926900f23420a9c4bc847e82030cf443f8441065a047409b8989069209bc2a186690202169406084bf044109be890826f0b3244a4636426f84de44821a4c9ab166649345ae8af1145a19a42d286531fc603045a084bf075a13f4881433d90fe0cb42cf834884430eb42c68e2304420cf2196c44108f20b6c196446fa3ea46c41898ad3025a288a196c441065a47cc4c4831308de2cca196c87f065914b65008a7916ba25245de4479888221fc2968ea885c300b423c407f84fa01fa06cc0d905c107c60f88d1e8afb0d6c0a3457b993e32a40598c528af31ef42d7457781ea2b121b6ca7d16c201641b68c728adf33e47aa4495a4ca3a1a0d2d26301ce14f41c481a481cb03942b043a7821e0e9a246c52b092a14ba118c46b117a08c424644d190da094c23584b9091b454424644978632343c2688df8834b0de424b40cf823217b433181a5019e3b0a09ed15102790db6096846e83df0db431481ee85b704c416d456d8dc204721eccc4d01322b4209ac13507b201122b5c5ed101d15964fa83e713c515666aa8f030b850c6e752880d1dbd029e02880a685130c6c92a4271831a1994239850d24c21a6c14485ff04e210ec78c4557846e0f7c050448f8c8a1f3a205c40b091d1556377811c843b087435f45138c1609620bac51302ea48121b2c2dd008904e61b281388aa7191c80845518412083427244e389c631622a5c1650c4d15162e285bf0bea1afa29fcad1189a026453341af9bce3d4a0d6c179035a06bc34d40bf806202fc08584b0865b0cb475444418dc20b12135c26d04d63c52075c66b04221ed205bc0eb016e00c20cec4410339146628c84fa8a7301647b44273977a16645dd4149850a12ec0a440658bc2199413980650d2d14b632886531776194432991f3178914962ef851a8a4711cc92e45219886303c1f38c268a3b1664754451b8a86467228cc02b1595145e5068a110b9a285225acc79096a2fa228ac4c90d590fe62a480b7816e0fe227cc0c5018e180a1b2c4f906ca31c2284cc5d02ca299a27dc5c5050616fa1b2c36106ca315a27cc36306ca313227bc519112d13d62d2902689ab3f4426a44f38b262842269c4d30b4a168c50044f18c8e42f2277c6650be64762272c2490005134614b84d087f30fe42e2417187fa05c2271c36718f5137687686ac877f3f241df8f4889b70a4c09a42b5909e0ad401843c99aaa3c0c3e642c39d9e0b0c6a943c38792136c1e183c51ae5136e6b583c71f9513566228c0f08a630b2269ca110b42280a268c2fd067113062608d210ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x26c48ed89ad1a26459c4d940659a2626cc13280cf00ca26c2067c22b019e087c1328ea90ca63a044d040cf843e099408e8599019e26b213cc46d09c233a4899908c84cf197426342659a2626cc13280591c9a2682132c9b5236226ca131c4ed209d094629e915a849b04747cc42498fe64122075c0eb0457344c4d9420781d604be7a189b281d70b148f989b101d604bc4da40eb840e26c48d8859501d626b210fc21f0aaa269c4d48453130611040f1864513263bdc73687d30b9208dc3bb880f22e216ac024421f934e26a422989830c8a0d6c47a899282ff0e040bf84c500aa0352108c2d9134908164d3820520a2459c4d642058b4a16642cf89a5135a41444d541df8aca2832066d167117e208c48040cb8196033430241d993c633b44c741c99eb23c6c7388ed71f361f5c6ae411989a22efa06dc1c7038a0a2408c80da836b0b1c13241a58a0e0c2a095c5ed051201ac331812a832b14e407040cf819e1bba0bdc6af0fc2129433b4179825e26c20b8c0591d5104be7a189b30d4e0b12095c56b04f23b42075c54301d60cf42b080e113550446017801f03ed0186926806081e303c4567410786861102078cb3117ce04440838c69023a03c48138b9c81e331940838c690c8a03c463386810e7e04742258ea918d618a43168d0f1662172415b8edf04a2123a083c2f31e862e746328b3118d6195c0788c670b9a192c82a830917cd03c60838b9d17ce04ac6328d1318d20384630853d01e104ae0838b9d025631ac1848b31054a192c7524107966204ac63582f317ce31a4083844a82571a9c5f38b3118ca476c6678c630b9214dc27889e7024a297a088c82303c607ac3708c60820f016415391f518c203ac63186510ce21f8439b84e5056d03c659882a50c963e0c2b040ef811e00a44bb892b1dba253c1f382bb1e8903b6265840481d303a488e8a0281d3165427940d5826e04cc088848a817f179c8bc40b585e20ffa056d0f32165028e0f1856c80f7195c184916280f304944a481bb074501ce29e83fb08e61462008c657002101be6018b67054e2a048078125141101b63258edf0c62403a031c4dd078501861b88b5e80bb00746924031a4c61164179853d24c6000c178866d090e0d54018838700ba124c23a806107e500c61789263090e0d34336801d005e076401884991f1901869318387015a0bcc00182f106aa0174817849280bb069422084c9071900c601882cd23f5013e14d833f08b20a74027846b09761aa402e830f075623a46e0843903bd017623580d50a1e20f2027c66d1a5a0a74145805d009e0c5c0a780e880bb041c16382ed00de016471d404f861e0eac210829b05e2000c0e48137076a16a46fe8e1d009e0c0c0b881791be6388407780631c2209241ac82af1ebd013e001829b03920bc409b80031bfa19b4696829d0a7242041bd903b0d020654401873f0c660ae45ba8b711f822d9a001c04f064e0174027831506320bc405f862100c214f422c824d000603b435f822a80c30174336804f062e0c5403080db00e6150c108806c80e70bc4027830306320c5418b805d017e188403080db025604dc0398a8502f501ce05a82c680c31884178805d017e04dc336804f062e0c5418c80c7038e14bc295848d09fa126c0ec8179048a0184051854321c5018603c80b6809f10f4178866d00ba013c07881c500c21d4c91e886b041a10dc06d4061829a0bc407881c5087a3a0405f805d009e01cc19a8061041a3d7c157812f245206d429384a7046601ec67d83d480f702dc03d8262836b0bc421e8e81017e0174027807301e2071419a8061041a12fc1194061826e19b40958061198e0ba421b83f70876149c0548ed10932347440781b502f7001471240f185e20174039804f1d0210f419c829701d2053c06d843908ad03a61788753246208142a8405d804e0bc4931801903ee009409580bf106204cc7598e0500763782027c66d009e190431f83f2809f0bc405f813700e6013c336812b087a16a466882e702f6053c108820d06b2036c050850101d20ce41a782e901ea017400280f11cba099a074c2110256087c1ee80051c4a01f414780e887bb0eac25f83dc8a5b477450a42f58a5a0bd458d8c4500b2030408e86e103c642cc5c6452d85ea311458d8bdd054e14b40f190308a5b0bd4622852d188e1104022452d85ea46c4622451f83c645da288cec10de90bd61f182f513ba2e3458d888723a2234c8e98c1889ef04940dd925089e308ec4f486f489cb078c370401180220c2479d41d799f6149a0cfc1d7033d13561ef846f163a289c5868a8d0c8a345a06cc0a101b21afa268c1eb15f111e60f5870c88df192c7cb445b933a08ec4e944279c0234640aa8e4e8417454410542b1856215321c6c36d1f0902d64c482ed00de041c05a42679e9e3bc480f8f32830f44344ce40e9857e3dac7998e2521f23a8a02ec0051ed63d3c11982351f223e246a0826701d20d6435181a1084e01747998187010e41820dac835036a041e03782ed0b9e041a15dc4f712ed02964668977112e192c90d4051814a006c02882ba85d32a1406d424585620ba2115c53d071a039a0f0c4b9007103b6740866d0a7a121c1a7855107f20e1c1228493055e07640f0830f04563d7c076848c87d7436c1f590ff0469116637786e1090e0dcc249444f997a) (ReplayFast.packedGroup 6 0x250c80584bd00e603c441c81290e85072e68981ca83a3402c25e88aa839721cc46580850106192c44a86810fb23c8437e872b0ef224ec0c4848103630d6c0448083010e34cc4b48415070a24a20d7c0650dea05ea0b6c16d00e506860d7842682ab0dfc5854107852a0482082c6811d521cfc08290f7249903be012813280b7170418385c4809f309c0098b1d17be30b427b8a5a804b03bc015802500b604da012c0ef029a19b40838917079e009400d847710ba00b409b838105620bc416f804f0469041e07784bb026d03be09b8489046203361788348814b134c009409d8a1a09e201ec029099200f2047cf39013a023c1819263019a0294487408f813a3acc79c809d01de3b74048808f011a1a0c15f8107019a23344b0894f121e25ec49582a7072a0f9c229900f0eee3cfc7568575088a3e72066c6550199041e93180491206041c4bb40ef813a205c681809d1e72498c04880ef019b00a422081e301990276190809d0a7a14ec33381a0828b2cec4118be8813b157c0a28319013a0e0c1b982cd0cce0a640a6847705de0f3410683a4813b199c1c18373059a1504321831902aa48d42fe809d084505160a283190362055433380c5088505161c18373059a0eb429d8145056906c643482fe83430bc424b4199865a2a6a0c0c56f21f905b637a8020820b11fc2cf826e81d303a450389ff0197167c037403d9f1a0afc046808f0116024475b8f491bbe00f473f82d505a63ca47d3920d03a206640d08e41020a0604400816d044616a41df86f10d06433c0658569192506867c6803d1cfe023c7a482d505a609ac046920d0116377c15f82e51e523c1c1cc8240807b022c6ef808f1e92023475b80251f1a0afc0e586df216a00f472081a105a23e9c906826d0482444478341a1811a3adc0e586e520da023c7a487151e5100f615f808d1d6e072c36f86c901223f240458ddf007a3f2a0c9c45507ad05ee689807f93a6019403f89cd02f647d44ca417b823a16542d1859f139e004c29289d080ff274c032817b0882078c3f1903300fe0adc4db862d00b219c20bdc7f713a5028e81987e321ee028c33840d7a07e01fe220903321a1004e03f80650026277c0bd80d70b3e01148d889e082f7004c4ef864502f6078c81f91772066016487b89b882f7004c4ef856d00263da44ef40138326265c68a89d900ca0a94325817b13b606dc00980d683270bcc4dc417b9a2616a416289de82cf0c248c8415ba23611e20aad26308b105162a38212824305ec5b840e3824a457a04bc0590ced01b6036807f90fe0bd2036c0d71722236446a864b1472038c5bf903b207e1f4c3e58803206640dc3e0812102aa1b845c585cd00fe2e04096814102b601b458286310c5a0da41ae839d0b5a36748be86a50c2a0f840d08a9d051a06c203fcb91028a05543708b8b0b9a038c5bf86070c96059c5c1807f0c5a475203fc6e117162e448be84e9012e1c7429885372186158c5c48587071201fc8154167841e1f1c5c48267170905563258a39207e40cc0f182bd024a26e20a2c145171e15b40f981f50c0e0a4408e81e30a7a236c325903f20660adc15182b4828b2e4432581451f322e3a0a2c1451472101c17b8a9d07d60e420a2cb7f01c7192c51c9113207e2e048198d491f7e0b8a06bcd1307dd0326235886d0972094c81184b08163055473e407380e62d5417b807307c62d52039c0b101921a9c0398b4f0ca214745a940c9823a01cc13940b19a162d5a039c073169a038406480591eba02c2064c0d700e701cc07180c880e7038c03986ee81c7038c16285ed028a146c5894145828a409c5774145858a17b48bc40e3a3b601cc68040d7819204743228a95009200845a680e10cce1a043e98ea90e9e1f04316804080e701cc064c44b16ad01ce1ad8a950c8a14f45158073164611040f180c880e70d6c5ab864f070a01cc3a88b3e819339b40648d16816346c45ab40978fe245f43dd84e9016216b204ac3e702ca494443786f503261cec39a873d0f821e343a286fb1fce135c34f81890c5e119c234823d047e025c04a85ad086a41fa05fc64b0fb1010e0f58535054e08ec8728fdf0fba1cec39a80430e521f043a28d3304b216bc2d981bd01c606042068275085e066484b40ada4ca0512020c167101a37a2010c02117ee02b45f8804101c1008679c8020815b00840568f3917ed02b622081e300822de48698b008083035c02c8041160202b40789129139502b6216802080830c4c58040219602010401080f10c92472c4e540419602078c0208e6717e602b48978bf6815b01040f18b010ace0d6c01080f105e6481c78089ca804319f45fb804117ae2c040108b790ca602b45f9859d0ce21f8439b90d1088102b60568b0080432c0433e8bf700822f5c02c81f922f2073c73385c917c2078c05f8bf5227e008205fc04117ee016405f91b117f107e60208bf30cfa2fdc02c86510ce21f8439b844103c62c0415e89cb024a292a020c04117ee2f5c5f885a3160247d4556404197e20bcc02040d785e62fda020cd1301c22fda003cdfb008246040e380068083035c27f81f90081036e06d852e82f32d2453689491759046608c8aa6825f049453940eb88561102067c3810aa90196132812f00ca03ac4d5826502f2101c102821080cb09940328207135501960328265019e)) (q (ReplayFast.packedGroup 6 0x11400c803b02220b6c11284da8033343c13e8e810032368c18c822f0cce00dc022866f004a0074015802f055e0a4c14e8443004e03ec1868514804b00dc012822f003e0a4c03190db009a107a031c33106c90096687827d0032368c18c822f0cce00dc00b81ad050621fc22183f9016e1564166802701f609140128134804f06cc0574019804e00640fb8eb3007500de13482c4802f143416286650d360c74033803b03c6005c6d180e10d2e178403583f1006d005e00b80070cde0a14264827f0a76060c9338270802f1104899886708da001c337809d1a3e35947ad83790aba005c35a8133027a07c4031817507fa1a3c349830f101e0ce417e86be813b02740518ce8813b122404e40a387020e1413b4039898200e2036c06d15d1026e05380f7065e159a04ac1951945010649e804102360a84757804118f22fa425a80950e961f0404d91db00dd026e63c809b06062cec15385371d9602ea04dc09b102e17248f6806e812b2cec1538de9219a0c0c207850880833f0c63d87f10e8a1eec056809518f2199459d8be9054e010406e80a318e102b659d8095028a07ac3708c70814b1cfc7e18680812b078c0a240838106025200ac0830029025e04186a481130e2c1b681391edd01fe83a806e80ef01fc64e80771e7230a203fcb4b0c8a0654645807f00b2035c5d7407f832a322c03b8c291f020e5c62f40779a26327403f81e300ed01fe6898c9d169642cc5d780590cee1f8439b90e517dd01de2208077191501961678115223d00fe24f8f748073349c6ae85731aed00de32281048067195c7a5401381b227f40098a110066278c0568a0d00ca192c3e987c10072145c01b83df0f8a037c2d6835b140614c42af40378026284406c89fd0066278c032864b011200dc0d1871c807300dc16b8033015a28340098a1100ca192c3e987c1006e238c037866304c204ec0c78495080100de06c89fd0026284401989e3015a019432581df0fa61ddc0ec8574802700cc4f180d913fa02b450680650c96004c5018535006e285401c89f503be14b43f88cc11ffa1e34315875522c60be403f40398026025c5014037807204ec1ef8036807302b401981df006f00dc01981d8806f004c056899d141a280c032845b0471004e4c7899d0066278c04480d913fa02b450680650c9600dc29885370ec601bc00981db1a0100de0568a0d08b601940568a0d0c9607f2019c089015a2834032864b0066285401b8a03039e01bc29b85d508b63b7a01bc0ad141a01940bd864b131e0e5434087290e7e1d3c01f899c806702240568a0d00ca192c4ce8033081600e4242817b08b640fc33282a7206600dc18d40338112061c50180f100ca26740568a0d0c9640fc85b9033014a0af408f803281e302244ce80ad141a01940bd898f01e6280c0c384031d06476c03786a901e103ce1ba91db029205bc23840f18b2e004a071d16f00dd036603f82fb1b66019206ac64b21e9030628984f08087020c02140ad815a0194411807e815b078c37081868147399c037409780ca022423691c913390226032864b0d021cfc16381ae801f150c0074033897600ca043c7071a8e335c359919a810b2cb451a80991535018e02a80d5009f04dc2ae8489010a0154099810d0da2454408f810f0c9a0e04113855d0cd20b848c183310c420e041c2835b03c6041c031804f09aa0362027c3e90496013a031c063034d021609b887f02fe021c0448489070a15740424089826e017435c805502ee1b3c2454087826e1b44079408580aa04dc06a835b044e04cc08682e503c6298491485290432075c0ce8137021a01748a8811f07d20ecc042811d236208c4199832514c2055c127807f13ee27144cf89e51cae283a042c06f010a021c2cd8fc903be0ccc0ab408795ca32ec0908c9918b22a2415e83e71a45021617a806f1886148458e85cb0a6e40042d640838112025c3228085010e020c44d889f055a1af2041c089012e0384078813f10fe025c04480e101e2020c0568653018224146ad80a30e91030607880890ce204742cc812b0db502b604280870d9a2342041c089010a021c04186db231a19c42cc8965120a02b422040838112038c32790eb023a150c041812711f623b44b2874f061216944038689233e0302041c089010a020c0438e6703c63f7c468887d01461c9c12e40e3810a021c4b680e31221025e0788096827f3f6c47641279cb622da078c7e30fee022204bc0970111038e73380ad83c63f7a044c0ad1c0e21cc044893b2156232a044c873112a03c44ba80e312d202140448083010e232c48690cd0e961ca43bb87c10362097422f85b281c703c44ba889501c6232a078c8cb10e622540428083010e24346ad874b0e9a1ca43bb86fb1a661c2c4b4893b0362117407340e38106021c2e940ad81e2072c056884b01e2072c056894d119621cc27b890c815b402c0fa8127015a12f441740ad824e074480584c30112021407184d709b218cc315862f08c21d54274864b2016022404384bd0cbe24fc85d8da30cb623dc2e488e10606356c266874b0e821f0416585b5027e24d425b84ef0bda02b414940e3a01602143ca86fd01c612f443241278e8607e4032812710ad07e604480850a161e543a7878f206e46946ad882083eb402c4588833097a24b409488f90fca356a078c1cb12be) (ReplayFast.packedGroup 6 0x37a43a287f12102073c7e141a7834e0114090813b002201cc47780d703ae3f0c3f887d9087e1d143dd87a500de008c82884e9209a01620ebc8ef01ae1aa402c845503ae073c8c441d79dee184431285790f9500460568045027600440eb8134819319b406441d7834e01140f98045034e05dc05a81d683e716a4014806f059210fc1788cda83e3073c03741df8c96021466441dba392035a0ecc36300b1075e47780d683ab0a9c15280f683a702348d080a283a3055c0f5815a839705a406b4005800a459206fc00501bd035e00280d6837b001419d4077800a01da012c005004906d6002836e804f00140134041800a0102017c005005d02160028084833300140cc4089800a02220d9c0050a7d004e002801282ab00140aa4119800a04620d8c005036901be002806e835f00141ec41ad800a0aea0d5c005089d069e0028746834700141d740ff800a03fa0cfc00523e10676002832c832f00147e34195800a48fa0c7c00506d9061e00284e28273001409c4183800a0b1a02fc00500bd05fe00281aa82f7001490a4179800a24aa0bbc005119905d600288c682e700144484171800a256a0b7c00512c105ae0028b9882b700145644157800a2cb20a7c00518b1052e0028c508293001452e4145800a29ca09fc005151104f60028a20827700145854135800a2be2098c005167504be0028ad0825700145724127800a2b7208ec00515cd046e0028ca6822b00145db4111800a32fa087c0051815041e0028bce820b00145f240fd800a2ac207dc005181103de0028b7c81a300145f440bb800a243a057c005121102b60028b74814700145534095800a2f2a047c005149d02360028a9a80fb001451a407b800a299a024c00518f501160028a87180e0114024403d82d6016a014c00516ea028c090400b800a0bc403d800b0ea600f432a806f00620a74336808f029e02ec1648e51005212bc1d5830e80f700f401882f10412085c2fe807b0ac60dcc1c1844900530014046802900fa243a03dc005006217f4178829d007a195414b863708860b240d58f350e8e0e5c009814b096900f604a807b039e00f405a4095800a0bc414e836d1f1200a405a807b800a00c4178829d052e19b42218e5103560b2479a82bb00ce48cc0a6844c80cf00141b68f8a8077143402d40058a7202bc0568081000a12a407b886d04a60c7c01d4005815a00141cb80ae800b00140ca81d500ce45cc14e8005032a19145818b6115e20c24327861b20a9019e0028195015e1914033809516062d84578807b01a2016a04ac0af032a02b48b98bc10c9e3aa4098826e80cf02bc0568195012a2ec40108ca112ae04c403340af815e03f42b681e3048e03ea07ec0af01f6147c22040af8a72065405740fb9a16001459e853915f503de35480ac81e705cc02d40f189ce016a075cce900b503a626f805a81c71bb402d40e186c2016206fc049153601cc5858747146a2cb404281210fa639b422988f10f82078c1ad80dd01c5035e5af801314f6049406b40d997f6016a06bcdb317fd033e29e8642819707ac0ad4007800e016a060c1eb032d02f629a86f50e761ca415381eb0182207a05dc5c920ae06aa05bc4b91f1902b643f80ad03c619bc02c824705b20482058c0c5046502b622080ac815f00140ff40ad81c200148f580ad01c22bc4329805923262d72056c0e100b200145b08645049a191410a824916b1029e0e980bc81471734024409d8b36016203fc647207e19fc2a940778b92173c03f407188a2016202dc09d00e2001403b864f02e2016a04ec2f300b501c60578ad7129e2d24101805b0fe201c43dd8c890062325405a806f01ba2fb2038d03f206607ac8728bec80b7344c02d801302f240cc101903e80b7029c0518071000a01dc3278d13040640ec81f87d30fc240cc3bb905b00b202dc08e85550ada14f41ad837d06e6078c02d8237013a3fac87b860f1452105c59040a381462a4c5508a1f10a62b32051c071000a01dc053839b014501c605380e11a26080c5a08ba714d60a940a08c5b00e21aa427a805880e301c45a040a7815a029c058800501c201dc5d38a6b0c9e0a943f589f2816f00148d88076816302b40538d131912344c8ac40ad9a2602b4057c87f193102b6053887f01d62eaa053cd1304062bb47238b48814746c40678058813b28f45508e6d172501c64aa803a80db0e9c0004067832a327a031c59301950166689806300b203f429c805880c7016429c80590c8a1fcc02c854f1fb600140364059963a296c5ef8045854e403c0928012806f01cc0de8020805f04bc0394027868228d2012cbff03d62c2a00cc0b11add005e2818347065214aa002c2c5000a00c40028441000a07cc002801700320fe493184770925006600b83f9000a04ac931853d0cca19bc32182b3033e043c6b483c919ba04042648916802f0b1400b800508820874332853d0a8a01c40188494800b14e416286a7058a001424180e107e219bc322903f1d5240cc074924d04de25241954005806e001400c866f07e9006600c80e1006e0baa002c01901c200dc1f88ea90cde04747578004803300641178059006e01143378025005e009c1a890e7083100be01b822f003201643378293004f0c6402282f110fe0ce416e837704020e4a012c0590076044416d82f105260dda00cc22f006e))) (q (q (ReplayFast.packedGroup 6 0x1f6481986e90f4a05b40ae81a708c902c604d887f00a2051c6d580d708d602a48e4812103ae07d2054c11f011a36cc07e409ba39e21fc04d40a386b610440ec409b813621b406b846b23c21244091835b0146049c0aa808d002604f40ce846511ca1e82051c46b09220d6c8f0886d01ae026c09180a300e6055406b86470276003c0ab88f10322095c80940a388d6076a04dc0d708d6019e033812a8123022c03e400f802e003a00ec66300dd003e0468011015a191c090809100e6007400781308123191c81d8803011a0044056807d000604d418481f0802f023400b801481171f4c370877703c645c42ab8e6c805b023c09680d0803700b400d8109110a03bc07140818c92098a033d1c90241007600e80ac80b711ac140405788c60104097405381160244204817880670bc403785370b5200a41648f9300ce02740f98121025613c407d402985e208bc68785ff0966070c058401f87ce0112004ce070052005c004887f00220232004c0171c0e00a40228009003e00ca004c0171c0e00a400481f305e221fc029817f0592389c064813680a707cc2378db301fa02ec05a8024806707cc0838033013601ba019c0a303e614dc2ea84f101ed00a670380090006014c040887f00ae04d4080813b015a00a40f680f102be00ca02bc0031c0e015a029c0090e22381c00480530a5603d40dc800303e63f0c0d8805b035e1094051809902d5014e703807d011e07cc6d9400990fe140c703811102ee030c02980091f8615dc25481f703bd0026703811100120bc409a80ad09d2031405441119c0e002417880568187140c703800905e207cc06180c1020702b409a80c5861204ea061ce0709d20024178908103e606cc054c0ad238e04d2029c87f1c0e00241788053026a015e0f980c080a7140c7038057003e00a603e80ad02760b040818fc2803f07cc8d040098012381c43f802901520ce40e380530872140c061801f00ae07cc060800301d9007e029801f06962182061c07d011a02b409d80110206000c0698fc3058204d2054c5031c0e21fc014830309d207cc05480ad02063f0c0988075217d02a670384e903e60c0c0d9402989d2002401480c50186071c19c83031c0e21fc0f980a906320304042818881530c0c0f981b306460234001801080530024703887f09d20444181818702ee09ec0d280ad015202146628dcb217e00a432b8184830f381c0048111060613a40f98187036736cc8e0810e830f141c218411183e60ce405481b9023a0442043c08701f904763718db301fa0414892808e822301f40428cc52041032e0f190d706b645bc06b836703a1026e23781e31cce0462004c009038a141429540098012381c0f9809b061e032c2958527066e12e425f83b1026e388470e81e71c49032e703809b03f103060ea900e813707cc0bb8db30175021e04c81048013002419383468013381c009800901820444065809b030e021c08e41879c0e02140d840cb80de032c04e811706fa41f420f40879c0e004c00480c10222061c043829f0209061e04d8e07036606c2043c0c10012026c703829d228604447e1806f052e0a2c0f98e03088e01140bf853709e203ec043846f04aa06c208ec12f011a0a7c07e411180de0f6c04e80cb853a04ac090806f052e07cc8a180fb1c06111c022817f0a6e13c2060c0c1066a2b12060c00903e6030429e8137037e3892060c29d1c0e05fc16481f3026e390a004ce0700de0a7414581f3001203042be81fe8183420406b81f3036a43d4030400981ae01bc0f98009036a018403181eb21e2032c0c3873b06b61ca412f8093083d002684081f300123ac40fe400981ae002408e80c10221002606b81ef025e002409541ff81ae19843d587cb03fa156c08e91ad025507f605691ad024107ce70381f283f3140418741f7824201c40ab412582ae04940a441f581ae420409181f522d601c447a807c83a702340ce81d281d313a407441f582ae05a40ad410383c20234008813b015a01f406b908106a61bf40fa81ed02ca040a0fad0a3030b000c09a405b8a4e12e481f8681206e1bf403e8131030611f4456818508c2016a0f9c11f10da060a008c029002106260c4813483e302b432b868903da0b0409d41898276001c03e816519d61d3437d818914c2060a0f6c0ad0242172401485cf00de034c12140f181a603c202dc15f00b501661db805883cf0ef402c41cd877601620d3c3c500b1064e1e08058831b0ee402c4175878e01620aac45500b1048e2d0805881df132c1d9405b89c2016a069c3fb00b5015e27e805a80a3015c077402b81160144054401d80e6007427484ed01e500763548059024201cc00e819303e1007609080730d52016422a9081209d005600e81a7005600540c6805a805742041288fc2802b0484039801500b2462433281cc802b01bc0d380150622018200ac1a7002a0c4406b40158d5204c481f87a7034e04840398e8d0cc207b40f3835f0d5204c4231813b0fb21e243f8878d099616a42038175115a01f40aa80d30246142c27591e90029007613481a6801f04ec3f8878d1fba003c02d822100f9003e007806f0a464022007c3fb0a86003c27d801d005607741ab41d780e6069c3548059024201f41289081095a004a0d3c121027601140d385c90b9600a403786631a1e1a6409a8303055a) (ReplayFast.packedGroup 6 0x2e43f812101f60124834813e800b00047e1800510fe00540908157026202343e987f10f821acc3a2801b008a002c85d806b0b9202cc048806080170004098800b09d200ec006816500f9006e0008fc300161f643c980dd047601bc01184e907da00ea00ac00b00023f0c00d801f072a1fc43e08745002a011400e80dd047601bc1e8803b0045007600e800a802b002c000801b054e00540a0812e802b002c0008fc3207e40cc1538041025a066c0f5801501ad007e43f8001032e002c37a80010149006e005800100f60a7c009400781ae04e409184aa800b002c43f8005029e048408d80070002012492f801b01c208b200ec1991b650016002801f004e0114005812700e605bc014806f016a045411d81710296051404c802b02da144439d873506060c1439487c10e8a007412e825b0d3e16c40f481e5051a0f941f08160805700bc00940298052001401380450016049c03982a70b9614dc01e8eee8053001401380450016049c039823b0c96052c01487c30e9e1a7c0b28144803b17242e5801d0d3100a602283e7001608ec06e8f0d1fe201bc31785c903f5009e0058045000e009c11d802902ae152c03e4029801608ec0f98007054e1bd4288873b0e6a0c0c3e0874501ba0c040378165236e17247f88148804f07cc003800b011a056c0b980830279007e0058005008a035c004807302e2049c02180bc800b002c01382a70012049c00280d7036e07ac03790e50cc617b42a18f5d0e6a1a643a28303006e08dc2e3849512b9001601380090002049c0a581450132001400f4027801201ca00fc6650a7a02ac036400b90fe03ec082813b01fa192c0058027004202fc3bc808f22e2007c1f380d7008a45540b480631eba03da00fc08b003e45c2013c00b020a03f409d80bb10fe03ec0478087004e34dc01484a9098a035c01283950f5e3a3406d806e805301c420b841306b607641ef83e701ae011405080e71ac61f32013c00b00ae04ec01680d1011e21fc07d80870276192c07e80af020a1f4c0a084a31f563c843e082ab05520da41ae81e3004a032c04b86e100de1bc4022809f1d2a238a005c13b0c96041443f800701f603f4010808f050e0d6c01381bd08de04741788319004a06e40058338804f047c075802c803704a4009401981e6034c2748428802b1b840f18142800321fc33e800108d6035c02880150246019a00ac015000211ac1e5801906b601741a24019802a000433e81e30031005633e8051002a21fc004801b02560554093401b800219f4028801510fe00240e5807302aa048200cd01301ad005633e8001004e3e240048015003219f400080d7004e004c32387d903a61e940f5807308ca01f200cc0d7064a3bd40a88102802b0064782867d0002035c0138a6103a621fc0f5801480330064028867d0002035c782801b03b23ebc01391511c7e21ec08c81991bba0604042401b8cfa00040e880d680333c1433e800101ae0144013801b002600647d781d903a100660898ab3071e38fc0268d6f0032056488f8ee280370004028805a800319f4028802b10da352443f818f007e006c02382270452159c0be80f9005200047048e1b1c02095c07f402988d600ac01f80510036089c2b386e10cfa21fc6a4886d008e004c0c7835b06f205f40638401005e004c0ef805f024a070402780e8803700ac45e867d007e0144015886d1a9221fc0c7801300360ccc0d0401b807e19f4028802b10da352443f818f004e11ac250849d093e006c6798e3f032638ba00dcd1b0026006c75a8d6f1d920ccc771401b81c6006c0c681931a9e34341bc8029086603bc77d843b014e00e4037401b9aae3eec755817502b2133c7d48ed31f66447c03280cf003500fe33e801300a200ac4368d4910fe063c7c48053009634f40c9803f1f09014e33e8051005621b402980f902fa38c4666405380a219f4009802b10da352443f818f1c4233647c480271d8a054c72f8f851a36127424f8ea101c63e1c7ba805f005e0494267818d0f89013e0ef86e1003e1f12015c87f0cfa004c029805500a211ac027841d070a073c23d839f0dde157c03792470216043431b83a900f2024c113833104320c9403484190666489c21c80ed0586072401580d900b2073427c807e81273de47b880591f1101e60278051039e19f403781e10026009c04e8095023604fc0909227012601e2027c67d00a6014423586d101360de4244804f0aba028c8c18f8503ce3ddc77083c90345026e02990ff0cfa047c0288027028e063c377809a8147013c05b818f1f11014e02980510ace1224072409b83be030406f4053a46e408a028c3970cfa035c32386a90976009c004801303a60144039807d010a06ec3ec86fb22c2062a028c67d0d52035c0f5805300a20492029c0d501ad00ce29985530836067a014cd61099e35b2013c163004e014c1c2838101520114336800905e221fc051818f1e6206b405a802902fe00ca029c09b0152004c013866d08d60bc443f80b1072e124409986b90da2082c0a680cd04364904014805302fe0ca40d440b18ace009a054c031004d028e1d081dd049d014e17882c9039e014c05a409ba46e009a03fc0451ae234bc2ea817a80a311bc03f811f0145009e0b180b10136047c0288147004e36ac009908101ae11ac05480c3239206ec03940c3a07e)) (q (ReplayFast.packedGroup 3 0x4ec00680d7001e0654019806f000e04d4178800306d60222003c0090016181c06b813b011a04c400791c5100602b40ca803300de00440b385c90a36001a006c009027602340058607002202b47e18031026a195c18487f120aa1d141e980768013002400a80fc8013002400a80d11f56023a004c01500120084068808f017e1bec0098105001a00d2009c01501a20024010802d0c96002c00d810f2076200c01281e3022e0554733808100ea0064009401b802a00940f180090042002c068864b000a199408b81551cce46fc03784e9013a3edc34b4015830636ca009c00b0c0e01bc0bf81ab013a02e2006c1bb0025) (ReplayFast.packedGroup 0 0xd130002002400586070006005c00240038012002c303808d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27910 : (runProg 6 (evenMask 217) (s27910,get4 s27910 0) p27910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h96 h104 h107 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s27910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R Z4891 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1920,(R Z5576 u93 93),Z1920,Z1920⟩,⟨Z2875,(R Z7077 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z194,(R Z4205 u86 86),Z194,Z194⟩,⟨(R u71 Z1169 71),(R Z5049 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5818,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7293,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4404 u93 93),Z387,Z387⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5333 u90 90) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6758,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3470,(R Z7555 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R (R Z4734 u76 76) u78 78) u86 86),Z657,Z657⟩,⟨Z1752,Z5444,Z1752,Z1752⟩,⟨Z2657,Z6888,Z2657,Z2657⟩,⟨Z3694,(R Z7756 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3995 u76 76) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1004 84),(R (R Z4935 u78 78) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,Z5682,Z1977,Z1977⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z7132 u28 28) u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z271,(R (R Z4260 u90 90) u93 93),Z271,Z271⟩,⟨(R u96 Z1228 96),(R Z5214 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2225 107),Z5840,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3318,(R (R Z7357 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z446,Z4504,Z446,Z446⟩,⟨Z1598,(R Z5365 u90 90),Z1598,Z1598⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6811,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3524,Z7620,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4784 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1787 u43 43),Z5468,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2678,Z6918,Z2678,Z2678⟩,⟨Z3760,Z7784,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4032 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z4961 u78 78),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z5702,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R (R Z7168 u44 44) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4298 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1352,(R Z5258 u86 86),Z1352,Z1352⟩,⟨(R u107 Z2274 107),Z6005,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3355,Z7438,Z3355,Z3355⟩⟩,⟨⟨Z496,Z4622,Z496,Z496⟩,⟨(R u1 Z1672 1),(R Z5391 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z7674 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R Z782 u32 32),(R Z4810 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1828,Z5498,Z1828,Z1828⟩,⟨(R (R Z2767 u118 118) u125 125),Z6986,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3806,(R Z7830 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4076 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5015 u78 78),Z1129,Z1129⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R Z7253 u28 28) u44 44),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4331,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,(R Z5304 u86 86),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6665 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3425,Z7478,Z3425,Z3425⟩⟩,⟨⟨Z602,Z4668,Z602,Z602⟩,⟨Z1723,(R Z5407 u90 90),Z1723,Z1723⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6869 u104 104),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3632,(R Z7721 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z859,(R Z4848 u76 76),Z859,Z859⟩,⟨Z1874,(R Z5535 u93 93),Z1874,Z1874⟩,⟨Z2853,Z7042,Z2853,Z2853⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3895 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R Z4896 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R Z5584 u93 93),Z1925,Z1925⟩,⟨Z2884,(R Z7090 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4214 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5054 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5826,Z2177,Z2177⟩,⟨(R (R Z3233 u61 61) u64 64),Z7300,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4413 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1566,(R (R Z5337 u90 90) u93 93),Z1566,Z1566⟩,⟨Z2437,Z6772,Z2437,Z2437⟩,⟨Z3489,Z7572,Z3489,Z3489⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4745 u76 76) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,Z5449,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z6892,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3713,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4006 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R (R Z4944 u78 78) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1987 7),Z5686,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7138,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4274 u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1244 57),(R Z5221 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2234 107),Z5854,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,Z7377,Z3323,Z3323⟩⟩,⟨⟨Z456,Z4547,Z456,Z456⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5369 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6817,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3531,(R (R Z7628 u44 44) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4792 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,Z5483,Z1794,Z1794⟩,⟨Z2719,Z6926,Z2719,Z2719⟩,⟨Z3775,(R Z7798 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4969 u78 78) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7190,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4306 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R Z5266 u86 86),Z1361,Z1361⟩,⟨(R Z2294 u76 76),(R Z6081 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,Z7455,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u43 43),Z4636,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1689 65),(R Z5395 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R Z6854 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,(R (R Z7683 u44 44) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4816 u76 76) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1837,Z5503,Z1837,Z1837⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩,⟨Z3825,(R (R Z7838 u44 44) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5020 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z5772,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7270 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R Z5315 u90 90),Z1390,Z1390⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3434,Z7506,Z3434,Z3434⟩⟩,⟨⟨Z615,Z4687,Z615,Z615⟩,⟨Z1730,(R Z5411 u90 90),Z1730,Z1730⟩,⟨Z2613,Z6873,Z2613,Z2613⟩,⟨Z3645,(R Z7735 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z881,(R Z4862 u76 76),Z881,Z881⟩,⟨Z1885,(R Z5549 u93 93),Z1885,Z1885⟩,⟨Z2859,(R Z7049 u44 44),Z2859,Z2859⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3974 u76 76) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R Z4901 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5664,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7108 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4245 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5198 u86 86) u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5831,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3255,Z7314,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u32 32),(R Z5355 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2441,Z6781,Z2441,Z2441⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4750 u76 76) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z5453,Z1762,Z1762⟩,⟨Z2665,(R Z6896 u104 104),Z2665,Z2665⟩,⟨Z3738,(R (R Z7766 u28 28) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4012 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4948 u78 78) u90 90),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5694,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7156 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4283 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R (R Z5233 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2238 107),Z5861,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3333,Z7385,Z3333,Z3333⟩⟩,⟨⟨Z462,Z4568,Z462,Z462⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5375 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2507,Z6828,Z2507,Z2507⟩,⟨Z3547,(R (R Z7647 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4796 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),Z5488,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6940,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,(R (R Z7813 u44 44) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4054 u78 78) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z4994 u78 78),Z1077,Z1077⟩,⟨Z2042,Z5736,Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z7198 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4315 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5275 u86 86),Z1372,Z1372⟩,⟨Z2313,Z6425,Z2313,Z2313⟩,⟨Z3384,Z7468,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),Z4646,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5399 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2563,(R Z6859 u44 44),Z2563,Z2563⟩,⟨Z3606,(R Z7696 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4823 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z5521 u93 93),Z1853,Z1853⟩,⟨Z2831,Z7010,Z2831,Z2831⟩,Z3830⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4114 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R Z5039 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7276 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4356,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5321 u90 90),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2411,Z6742,Z2411,Z2411⟩,⟨Z3445,(R (R Z7529 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z623,Z4702,Z623,Z623⟩,⟨Z1740,(R Z5415 u90 90),Z1740,Z1740⟩,⟨Z2629,(R Z6877 u104 104),Z2629,Z2629⟩,⟨Z3656,(R (R Z7746 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z888 u20 20),(R Z4867 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1895,(R Z5566 u93 93),Z1895,Z1895⟩,⟨Z2864,Z7057,Z2864,Z2864⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R (R Z4925 u78 78) u86 86),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5669,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7122,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z267,(R Z4254 u90 90),Z267,Z267⟩,⟨(R u96 Z1217 96),(R (R Z5205 u86 86) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2219 107),Z5835,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7337,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4489,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1586 96),(R Z5359 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2451,(R Z6788 u104 104),Z2451,Z2451⟩,⟨Z3517,(R Z7613 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4773 u76 76) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1766,Z5462,Z1766,Z1766⟩,⟨Z2671,Z6900,Z2671,Z2671⟩,⟨Z3756,(R Z7777 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4023 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R Z4954 u78 78),Z1028,Z1028⟩,⟨(R u71 Z2018 71),Z5698,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7161 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4292 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5253 u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),Z5868,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3341,Z7405,Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4582,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5379 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 Z2521 57),(R Z6841 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,Z7661,Z3566,Z3566⟩⟩,⟨⟨Z758,(R Z4801 u76 76),Z758,Z758⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨Z2758,(R Z6972 u28 28),Z2758,Z2758⟩,⟨Z3800,(R (R Z7823 u44 44) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4060 u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4999 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2050,Z5750,Z2050,Z2050⟩,⟨(R u57 Z3033 57),(R Z7234 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4323,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1377,(R Z5291 u86 86),Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6549 u28 28) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R Z7474 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z557,Z4662,Z557,Z557⟩,⟨Z1706,(R Z5403 u90 90),Z1706,Z1706⟩,⟨(R Z2585 u54 54),(R Z6865 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3611,(R Z7716 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),(R Z4844 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5526 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2849,Z7024,Z2849,Z2849⟩,Z3839⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4192 u86 86) u90 90),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1161 71),(R Z5044 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7281 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4391 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,(R Z5325 u90 90),Z1461,Z1461⟩,⟨(R Z2426 u43 43),Z6752,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3454,Z7546,Z3454,Z3454⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4722,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1746,(R Z5424 u93 93),Z1746,Z1746⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,⟨Z3677,(R (R Z7752 u28 28) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z917,(R Z4883 u76 76),Z917,Z917⟩,⟨Z1903,(R Z5571 u93 93),Z1903,Z1903⟩,⟨Z2869,Z7069,Z2869,Z2869⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R Z4892 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1922,(R Z5579 u93 93),Z1922,Z1922⟩,⟨Z2876,(R Z7078 u44 44),Z2876,Z2876⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4206 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5050 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z5820,Z2164,Z2164⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5334 u90 90) u93 93),Z1553,Z1553⟩,⟨(R u107 Z2433 107),(R Z6759 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,Z7556,Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R (R Z4735 u76 76) u78 78) u90 90),Z663,Z663⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,⟨Z3696,(R (R Z7757 u28 28) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3996 u76 76) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R (R Z4936 u78 78) u86 86),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),Z5683,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2933 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z286,(R Z4266 u90 90),Z286,Z286⟩,⟨Z1235,(R Z5217 u86 86),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z5842,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,(R (R Z7360 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z447,Z4506,Z447,Z447⟩,⟨(R Z1605 u93 93),(R Z5366 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6812,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3525,(R Z7621 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5470,Z1788,Z1788⟩,⟨Z2680,Z6920,Z2680,Z2680⟩,⟨Z3761,(R Z7785 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4036 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z4963 u78 78),Z1046,Z1046⟩,⟨Z2031,Z5703,Z2031,Z2031⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7172 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4300 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,(R Z5262 u86 86),Z1355,Z1355⟩,⟨(R u107 Z2276 107),Z6029,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3357,(R Z7447 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z499,Z4623,Z499,Z499⟩,⟨(R u1 Z1674 1),(R Z5392 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2544 121),(R Z6847 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7675,Z3579,Z3579⟩⟩,⟨⟨(R Z783 u32 32),(R Z4811 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1830,Z5499,Z1830,Z1830⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6993 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3809,(R (R Z7833 u44 44) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4082 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5016 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z7256 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4332,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1387,(R Z5305 u86 86),Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6673 u44 44) u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3427,(R (R Z7481 u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z605,Z4670,Z605,Z605⟩,⟨Z1724,(R Z5408 u90 90),Z1724,Z1724⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6870 u44 44),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3633,(R (R Z7723 u44 44) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z864,(R Z4857 u76 76),Z864,Z864⟩,⟨Z1876,(R Z5539 u93 93),Z1876,Z1876⟩,⟨Z2854,(R Z7043 u28 28),Z2854,Z2854⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3911 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z4897 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,(R Z5586 u93 93),Z1928,Z1928⟩,⟨Z2885,(R Z7091 u44 44),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5055 u78 78),Z1182,Z1182⟩,⟨(R (R Z2183 u110 110) u122 122),Z5827,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7301,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1572,(R (R Z5338 u90 90) u93 93),Z1572,Z1572⟩,⟨(R u107 Z2438 107),Z6773,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4746 u76 76) u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1759,Z5450,Z1759,Z1759⟩,⟨(R Z2662 u116 116),Z6893,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3715,(R (R Z7762 u28 28) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4008 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z4945 u78 78) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1990 7),Z5687,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7139,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4275 u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1245 57),(R (R Z5223 u86 86) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2235 107),Z5855,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3326,(R Z7378 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z458,Z4548,Z458,Z458⟩,⟨(R u96 Z1637 96),(R Z5370 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6819 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3534,Z7637,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4793 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1796 107),Z5485,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2735,(R Z6928 u44 44),Z2735,Z2735⟩,⟨Z3776,(R Z7801 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4043 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R (R Z4972 u78 78) u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2036,Z5714,Z2036,Z2036⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4307 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5267 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6269,Z2295,Z2295⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨(R Z519 u43 43),Z4640,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1692 65),(R Z5396 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6856,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R Z7691 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4819 u76 76) u93 93),Z811,Z811⟩,⟨(R Z1844 u44 44),Z5506,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2826,(R Z7000 u28 28),Z2826,Z2826⟩,⟨Z3827,(R (R (R Z7844 u44 44) u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4104 u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5030 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5773,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),Z7272,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4346,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5316 u90 90),Z1391,Z1391⟩,⟨Z2403,Z6737,Z2403,Z2403⟩,⟨Z3437,Z7511,Z3437,Z3437⟩⟩,⟨⟨Z618,Z4688,Z618,Z618⟩,⟨Z1734,(R Z5412 u90 90),Z1734,Z1734⟩,⟨Z2619,(R (R Z6874 u44 44) u104 104),Z2619,Z2619⟩,⟨Z3647,(R (R Z7739 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z882,(R Z4863 u76 76),Z882,Z882⟩,⟨Z1888,(R Z5561 u93 93),Z1888,Z1888⟩,⟨Z2860,Z7053,Z2860,Z2860⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3976 u76 76) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z4902 u76 76),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),Z5666,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7112,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4246 u86 86),Z247,Z247⟩,⟨(R Z1206 u32 32),(R (R Z5200 u86 86) u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5832,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3256,Z7326,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),Z4476,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1579,(R Z5356 u90 90),Z1579,Z1579⟩,⟨Z2443,(R Z6783 u28 28),Z2443,Z2443⟩,⟨Z3503,Z7599,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z5456,Z1763,Z1763⟩,⟨Z2667,(R Z6897 u44 44),Z2667,Z2667⟩,⟨Z3739,(R (R Z7768 u28 28) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4019 u76 76),Z35,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4949 u78 78) u90 90),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1996 7),Z5695,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7158 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4284 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5247 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2239 107),Z5864,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3335,(R Z7386 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4570,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5376 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 Z2509 57),Z6832,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R (R Z7650 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4797 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5489,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6942 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R Z7818 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4056 u78 78) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z4996 u78 78),Z1079,Z1079⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z7209,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4316 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z5276 u86 86),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z6489,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,(R Z7469 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z547,Z4648,Z547,Z547⟩,⟨(R u65 Z1701 65),(R Z5400 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z6861 u116 116),Z2576,Z2576⟩,⟨Z3608,Z7699,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4824 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R Z5522 u93 93),Z1859,Z1859⟩,⟨Z2833,Z7016,Z2833,Z2833⟩,Z3833⟩⟩,⟨⟨⟨Z163,(R Z4115 u78 78),Z163,Z163⟩,⟨(R u7 Z1148 7),(R Z5040 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5778,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7278 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4362,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1427 96),(R Z5322 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2415,(R Z6743 u104 104),Z2415,Z2415⟩,⟨Z3446,Z7533,Z3446,Z3446⟩⟩,⟨⟨Z625,Z4704,Z625,Z625⟩,⟨Z1741,(R Z5416 u90 90),Z1741,Z1741⟩,⟨Z2632,(R (R Z6879 u44 44) u116 116),Z2632,Z2632⟩,⟨Z3663,(R Z7748 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z894 84),(R Z4877 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R Z5567 u93 93),Z1897,Z1897⟩,⟨Z2865,(R Z7058 u28 28),Z2865,Z2865⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R (R Z4926 u78 78) u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5670,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7123 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z268,(R Z4255 u90 90),Z268,Z268⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5206 u86 86) u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u107 Z2220 107),Z5836,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7342,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4491,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1588 96),(R Z5360 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,(R Z6789 u44 44),Z2454,Z2454⟩,⟨Z3519,(R Z7616 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4774 u76 76) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,Z5463,Z1768,Z1768⟩,⟨Z2672,Z6901,Z2672,Z2672⟩,⟨Z3757,(R Z7780 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4026 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z4956 u78 78),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5699,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7162,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4294 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1312 u28 28),(R Z5254 u86 86),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2270 107),Z5869,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z7417,Z3351,Z3351⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4583,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,(R Z5380 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6842 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7667,Z3568,Z3568⟩⟩,⟨⟨Z771,(R Z4803 u76 76),Z771,Z771⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2761,Z6976,Z2761,Z2761⟩,⟨Z3801,(R Z7824 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R Z4064 u78 78),Z88,Z88⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5000 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨(R u121 Z3045 121),Z7242,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4324,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5295 u86 86),Z1379,Z1379⟩,⟨Z2332,(R Z6565 u28 28),Z2332,Z2332⟩,⟨Z3413,(R Z7475 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4665,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1712,(R Z5404 u90 90),Z1712,Z1712⟩,⟨(R Z2586 u54 54),Z6866,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3613,(R Z7718 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z4845 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1868 u116 116),(R Z5527 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2850,(R Z7025 u116 116),Z2850,Z2850⟩,Z3841⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4196 u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1163 71),(R Z5045 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5786,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7282,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4399 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R Z5326 u90 90),Z1464,Z1464⟩,⟨(R Z2427 u43 43),Z6753,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3456,(R Z7552 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z651 u93 93),Z4724,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1749,(R Z5428 u93 93),Z1749,Z1749⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,⟨Z3689,(R Z7753 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z932,(R Z4886 u76 76),Z932,Z932⟩,⟨Z1905,(R Z5572 u93 93),Z1905,Z1905⟩,⟨Z2872,Z7070,Z2872,Z2872⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z4893 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,(R Z5580 u93 93),Z1923,Z1923⟩,⟨Z2877,(R Z7085 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4210 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5051 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z5822,Z2166,Z2166⟩,⟨Z3231,Z7296,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R Z4411 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1564,(R (R Z5335 u90 90) u93 93),Z1564,Z1564⟩,⟨(R u107 Z2434 107),(R Z6760 u44 44),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R (R Z7559 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4736 u76 76) u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1755,Z5447,Z1755,Z1755⟩,⟨Z2659,Z6890,Z2659,Z2659⟩,⟨Z3708,(R (R (R Z7759 u28 28) u44 44) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4002 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R (R Z4937 u78 78) u90 90),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),Z5684,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4268 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),(R Z5219 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2228 107),Z5847,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨Z452,Z4508,Z452,Z452⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5367 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2487,(R Z6813 u104 104),Z2487,Z2487⟩,⟨Z3527,Z7622,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4787 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u43 43),Z5481,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2683,(R Z6922 u28 28),Z2683,Z2683⟩,⟨Z3762,Z7786,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4038 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1047,(R Z4965 u78 78),Z1047,Z1047⟩,⟨Z2032,Z5705,Z2032,Z2032⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7181,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4304 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R Z5263 u86 86),Z1358,Z1358⟩,⟨Z2279,(R Z6061 u28 28),Z2279,Z2279⟩,⟨Z3359,(R (R Z7448 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z514,Z4626,Z514,Z514⟩,⟨(R u1 Z1675 1),(R Z5393 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7676 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u96 Z794 96),(R Z4812 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1831,Z5500,Z1831,Z1831⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3823,(R Z7834 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4083 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5018 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),Z5770,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7259,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4340,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5310 u86 86),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),Z6713,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3428,(R (R Z7484 u44 44) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z609,Z4683,Z609,Z609⟩,⟨Z1726,(R Z5409 u90 90),Z1726,Z1726⟩,⟨(R (R Z2611 u118 118) u122 122),Z6871,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3635,(R (R Z7728 u44 44) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z869,(R Z4858 u76 76),Z869,Z869⟩,⟨Z1877,(R Z5540 u93 93),Z1877,Z1877⟩,⟨Z2855,Z7047,Z2855,Z2855⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3914,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R Z4899 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1931,Z5660,Z1931,Z1931⟩,⟨Z2888,Z7098,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1198,(R (R Z5196 u86 86) u90 90),Z1198,Z1198⟩,⟨(R (R Z2185 u110 110) u122 122),Z5828,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7303 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1574 u32 32),(R Z5352 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2439 107),(R Z6774 u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨Z705,(R (R Z4748 u76 76) u78 78),Z705,Z705⟩,⟨Z1760,Z5451,Z1760,Z1760⟩,⟨(R Z2663 u116 116),Z6894,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4010 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4946 u78 78) u90 90),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7152,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4276 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R (R Z5228 u86 86) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2236 107),Z5856,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3327,(R Z7383 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z459,Z4559,Z459,Z459⟩,⟨(R u96 Z1638 96),(R Z5371 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6823,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3545,Z7642,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4794 u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),Z5486,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6934,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,(R (R Z7808 u44 44) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4044 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4976 u78 78) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2038,Z5715,Z2038,Z2038⟩,⟨Z3018,Z7196,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R Z4308 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z5269 u86 86),Z1369,Z1369⟩,⟨Z2308,Z6325,Z2308,Z2308⟩,⟨Z3378,Z7462,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z535 107),Z4643,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),(R Z5397 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,Z6857,Z2556,Z2556⟩,⟨Z3595,(R (R Z7692 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4820 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1846,Z5507,Z1846,Z1846⟩,⟨Z2827,Z7001,Z2827,Z2827⟩,⟨Z3828,(R (R Z7845 u44 44) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u78 78),Z141,Z141⟩,⟨(R u7 Z1143 7),(R Z5034 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7273 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4347,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5319 u90 90),Z1392,Z1392⟩,⟨Z2404,(R Z6738 u28 28),Z2404,Z2404⟩,⟨Z3441,Z7516,Z3441,Z3441⟩⟩,⟨⟨Z620,Z4691,Z620,Z620⟩,⟨Z1735,(R Z5413 u90 90),Z1735,Z1735⟩,⟨Z2620,(R Z6875 u104 104),Z2620,Z2620⟩,⟨Z3649,(R Z7742 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z883,(R Z4865 u76 76),Z883,Z883⟩,⟨Z1893,(R Z5564 u93 93),Z1893,Z1893⟩,⟨Z2862,Z7054,Z2862,Z2862⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3982 u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z4903 u76 76),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),Z5667,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7117,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z262,(R Z4247 u86 86),Z262,Z262⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5201 u86 86) u90 90),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2216 107),Z5833,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3257,(R Z7333 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z427 65),Z4484,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1584 96),(R Z5357 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2444 107),Z6786,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,(R Z7601 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4770 u76 76) u86 86) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z5459,Z1764,Z1764⟩,⟨Z2668,Z6898,Z2668,Z2668⟩,⟨Z3741,Z7770,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4020 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4950 u78 78) u90 90),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1997 7),Z5696,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7159 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4286 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5248 u86 86),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u107 Z2240 107),Z5866,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3337,(R (R Z7390 u104 104) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4575,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5377 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2512 57),Z6833,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R Z7651 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4798 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z5491,Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6953,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3786,(R Z7819 u44 44),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4058 u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z4997 u78 78),Z1082,Z1082⟩,⟨Z2047,Z5740,Z2047,Z2047⟩,⟨(R u57 Z3029 57),Z7221,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4321,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R Z5287 u86 86),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6509,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R Z7470 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z548,Z4650,Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z5401 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u54 54),Z6863,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3609,Z7712,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R Z4841 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5524 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2836,(R Z7022 u104 104),Z2836,Z2836⟩,Z3835⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4116 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z5042 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7279 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1429 84),(R Z5323 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2423 u43 43),(R Z6744 u44 44),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,(R Z7534 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z638,Z4715,Z638,Z638⟩,⟨Z1743,(R Z5417 u90 90),Z1743,Z1743⟩,⟨Z2633,(R Z6881 u116 116),Z2633,Z2633⟩,⟨Z3670,(R (R Z7749 u28 28) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z906 84),(R Z4881 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,(R Z5569 u93 93),Z1899,Z1899⟩,⟨Z2866,Z7062,Z2866,Z2866⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),(R (R Z4927 u78 78) u86 86),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5680,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7130 u28 28),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z269,(R Z4256 u90 90),Z269,Z269⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5210 u86 86),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u107 Z2222 107),Z5837,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3263 u125 125),Z7347,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨(R u96 Z1589 96),(R Z5361 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2463,(R Z6791 u116 116),Z2463,Z2463⟩,⟨Z3521,(R Z7618 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4782 u76 76) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,Z5466,Z1771,Z1771⟩,⟨Z2674,Z6911,Z2674,Z2674⟩,⟨Z3758,(R Z7782 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4028 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z4958 u78 78),Z1038,Z1038⟩,⟨(R u71 Z2021 71),Z5700,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R (R Z7163 u44 44) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4295 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5255 u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2271 107),Z5871,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4584,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u1 Z1663 1),(R Z5381 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,Z7672,Z3569,Z3569⟩⟩,⟨⟨(R Z779 u32 32),(R Z4807 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1824,Z5496,Z1824,Z1824⟩,⟨Z2764,Z6981,Z2764,Z2764⟩,⟨Z3803,(R (R Z7825 u104 104) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4068 u78 78) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5010 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,Z5766,Z2053,Z2053⟩,⟨(R u121 Z3046 121),(R Z7251 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4328,Z334,Z334⟩,⟨Z1384,(R Z5296 u86 86),Z1384,Z1384⟩,⟨Z2336,Z6577,Z2336,Z2336⟩,⟨Z3422,Z7476,Z3422,Z3422⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4666,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1717,(R Z5405 u90 90),Z1717,Z1717⟩,⟨Z2596,(R Z6867 u116 116),Z2596,Z2596⟩,⟨Z3620,(R Z7719 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z4846 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5529 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2851,(R (R Z7029 u104 104) u116 116),Z2851,Z2851⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4199 u86 86) u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1165 71),(R Z5046 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5787,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7285 u104 104) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4400 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5328 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R Z6754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,(R Z7553 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z653,Z4730,Z653,Z653⟩,⟨Z1750,(R Z5429 u93 93),Z1750,Z1750⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,⟨Z3690,(R (R Z7754 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨Z935,(R Z4887 u76 76),Z935,Z935⟩,⟨Z1911,(R Z5574 u93 93),Z1911,Z1911⟩,⟨Z2873,(R Z7072 u28 28),Z2873,Z2873⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z4895 u76 76),Z943,Z943⟩,⟨Z1924,(R Z5582 u93 93),Z1924,Z1924⟩,⟨Z2878,Z7089,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4212 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5052 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z5825,Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7297 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4412 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1565,(R (R Z5336 u90 90) u93 93),Z1565,Z1565⟩,⟨Z2435,(R Z6762 u116 116),Z2435,Z2435⟩,⟨Z3473,(R (R Z7562 u44 44) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4737 u76 76) u78 78) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,Z5448,Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z6891 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3710,(R (R Z7760 u28 28) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4004 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),(R (R Z4940 u78 78) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1986 7),Z5685,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),(R Z7136 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4272 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5220 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2233 107),Z5850,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨Z453,Z4546,Z453,Z453⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5368 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6816 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3530,(R (R Z7625 u104 104) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4788 u76 76) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1791 u43 43),Z5482,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2689 u20 20),Z6925,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3763,(R (R Z7792 u44 44) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4040 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R (R Z4967 u78 78) u93 93),Z1049,Z1049⟩,⟨Z2033,Z5706,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7182,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4305 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R Z5265 u86 86),Z1359,Z1359⟩,⟨Z2280,Z6077,Z2280,Z2280⟩,⟨Z3372,(R Z7452 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u43 43),Z4628,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1680,(R Z5394 u90 90),Z1680,Z1680⟩,⟨(R u121 Z2548 121),Z6850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7677,Z3591,Z3591⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4814 u76 76) u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨(R Z2771 u125 125),(R (R Z6996 u28 28) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3824,(R Z7837 u44 44),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5019 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5771,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3057 121),Z7265,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4342,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5312 u86 86),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z6724,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,Z7495,Z3430,Z3430⟩⟩,⟨⟨Z611,Z4684,Z611,Z611⟩,⟨Z1729,(R Z5410 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6872 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3642,(R Z7729 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z871,(R Z4861 u76 76),Z871,Z871⟩,⟨Z1879,(R Z5544 u93 93),Z1879,Z1879⟩,⟨Z2856,(R Z7048 u104 104),Z2856,Z2856⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z4900 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨Z2897,Z7101,Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4244 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5197 u86 86) u90 90),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2186 u122 122),Z5829,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3254,(R Z7310 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1577 u32 32),(R Z5353 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2440 107),(R Z6777 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4749 u76 76) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨(R Z2664 u116 116),Z6895,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3737,(R (R Z7765 u28 28) u44 44),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4011 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4947 u78 78) u90 90),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5693,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7153 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4282 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),(R (R Z5232 u86 86) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2237 107),Z5860,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3331,(R Z7384 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z461,Z4562,Z461,Z461⟩,⟨(R u96 Z1640 96),(R Z5372 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6824 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3546,(R Z7646 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4795 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z5487,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6939,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,(R (R Z7810 u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4046 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4977 u78 78) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2041,Z5735,Z2041,Z2041⟩,⟨(R u57 Z3019 57),(R Z7197 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4310 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5270 u86 86),Z1370,Z1370⟩,⟨Z2310,Z6377,Z2310,Z2310⟩,⟨Z3382,(R Z7466 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z538 107),Z4644,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6858 u104 104),Z2560,Z2560⟩,⟨Z3596,(R (R Z7695 u28 28) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4821 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z5508,Z1848,Z1848⟩,⟨Z2830,Z7003,Z2830,Z2830⟩,⟨Z3829,(R (R Z7851 u44 44) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z152,(R Z4112 u78 78),Z152,Z152⟩,⟨(R u7 Z1145 7),(R Z5036 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z5776,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7274 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z5320 u90 90),Z1393,Z1393⟩,⟨Z2409,Z6741,Z2409,Z2409⟩,⟨Z3443,(R Z7525 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z621,Z4700,Z621,Z621⟩,⟨Z1738,(R Z5414 u90 90),Z1738,Z1738⟩,⟨Z2623,(R (R Z6876 u104 104) u116 116),Z2623,Z2623⟩,⟨Z3651,(R (R Z7743 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z887 u20 20),(R Z4866 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R Z5565 u93 93),Z1894,Z1894⟩,⟨Z2863,Z7056,Z2863,Z2863⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z997 84),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5668,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7118 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z265,(R Z4248 u86 86),Z265,Z265⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5203 u86 86) u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2217 107),Z5834,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7334,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4486,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1585 96),(R Z5358 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2446 107),Z6787,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3506,Z7612,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4772 u76 76) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨Z2669,(R Z6899 u116 116),Z2669,Z2669⟩,⟨Z3754,Z7776,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z4951 u78 78) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5697,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7160,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4291 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5250 u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2241 107),Z5867,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3339,(R (R Z7393 u44 44) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4580,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1649 96),(R Z5378 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2518 57),(R Z6837 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7654,Z3564,Z3564⟩⟩,⟨⟨Z754,(R (R Z4799 u76 76) u93 93),Z754,Z754⟩,⟨Z1819,Z5492,Z1819,Z1819⟩,⟨Z2757,Z6965,Z2757,Z2757⟩,⟨Z3799,Z7820,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4059 u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R Z4998 u78 78),Z1088,Z1088⟩,⟨Z2048,Z5741,Z2048,Z2048⟩,⟨(R u57 Z3031 57),Z7232,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5290 u86 86),Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6545 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,(R Z7472 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z551,Z4654,Z551,Z551⟩,⟨(R u65 Z1704 65),(R Z5402 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u54 54),(R Z6864 u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3610,(R Z7713 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1866 u104 104),(R Z5525 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2848,(R Z7023 u44 44),Z2848,Z2848⟩,Z3837⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4190 u86 86) u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1158 71),(R Z5043 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5782,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7280,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4383 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5324 u90 90),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2425,(R Z6746 u116 116),Z2425,Z2425⟩,⟨Z3452,Z7540,Z3452,Z3452⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4716,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R Z5419 u93 93),Z1744,Z1744⟩,⟨Z2639,(R Z6883 u116 116),Z2639,Z2639⟩,⟨Z3675,(R (R Z7750 u28 28) u44 44),Z3675,Z3675⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4882 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1900,(R Z5570 u93 93),Z1900,Z1900⟩,⟨Z2868,Z7068,Z2868,Z2868⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R (R Z4929 u78 78) u86 86),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5681,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7131 u28 28),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4259 u90 90) u93 93),Z270,Z270⟩,⟨(R u84 Z1227 84),(R Z5211 u86 86),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2224 107),Z5838,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3317,(R Z7356 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z440,Z4496,Z440,Z440⟩,⟨Z1597,(R Z5362 u90 90),Z1597,Z1597⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6800,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3522,(R Z7619 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4783 u76 76) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1777,Z5467,Z1777,Z1777⟩,⟨Z2677,Z6917,Z2677,Z2677⟩,⟨Z3759,(R Z7783 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R Z4960 u78 78),Z1041,Z1041⟩,⟨(R u71 Z2022 71),Z5701,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4296 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5256 u86 86),Z1341,Z1341⟩,⟨(R u107 Z2273 107),Z5872,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3353,(R Z7430 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z493,Z4587,Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5390 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,(R Z7673 u104 104),Z3570,Z3570⟩⟩,⟨⟨Z780,(R Z4808 u76 76),Z780,Z780⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6982 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3805,(R (R Z7828 u44 44) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4074 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5014 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2055,Z5767,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7252 u28 28) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1385,(R Z5301 u86 86),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6653 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3424,(R Z7477 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨Z1720,(R Z5406 u90 90),Z1720,Z1720⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6868,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3627,Z7720,Z3627,Z3627⟩⟩,⟨⟨(R u65 Z856 65),(R Z4847 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5530 u93 93),Z1871,Z1871⟩,⟨Z2852,(R (R Z7032 u44 44) u116 116),Z2852,Z2852⟩,Z3858⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4200 u86 86) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1167 71),(R Z5048 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z5817,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7288 u44 44) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4403 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5330 u90 90) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2430,Z6757,Z2430,Z2430⟩,⟨Z3469,Z7554,Z3469,Z3469⟩⟩,⟨⟨Z654,Z4732,Z654,Z654⟩,⟨Z1751,Z5443,Z1751,Z1751⟩,⟨Z2656,Z6887,Z2656,Z2656⟩,⟨Z3691,(R (R Z7755 u28 28) u44 44),Z3691,Z3691⟩⟩,⟨⟨(R Z938 u20 20),(R Z4889 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,(R Z5575 u93 93),Z1919,Z1919⟩,⟨Z2874,Z7076,Z2874,Z2874⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27910 ok27910)
