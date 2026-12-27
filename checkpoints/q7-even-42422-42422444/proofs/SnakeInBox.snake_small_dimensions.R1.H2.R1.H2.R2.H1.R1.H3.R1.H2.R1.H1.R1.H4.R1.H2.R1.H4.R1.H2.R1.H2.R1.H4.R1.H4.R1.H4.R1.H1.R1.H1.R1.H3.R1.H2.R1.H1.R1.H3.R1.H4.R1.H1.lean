import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35803 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293455) (lf 130855172161606) (lf 155653)) (node (lf 10671579287) (lf 963875882433953856) (lf 10671579287) (lf 10671579287)) (node (lf 16711622839) (lf 9150503889449974857772) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672278) (lf 7453277314084833198088) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 106507) (lf 3350935) (lf 106507) (lf 106507)) (node (lf 1351843) (lf 918817891967795224) (lf 1351843) (lf 1351843)) (node (lf 1441187619047604256) (lf 136351522422836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818512) (lf 111060070252556) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 9150503878454858579992) (lf 129205167055019) (lf 129205167055019)) (node (lf 118210990497987) (lf 8634085135074296856634) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908967) (lf 828750302701420570) (lf 1908967) (lf 1908967))) (node (node (lf 6715326495144419672198) (lf 864785695783780396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 1053947873035026460) (lf 1466419) (lf 1466419)) (node (lf 7449731143) (lf 9150548947436481200212) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 7305703377987562766374) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 35736342700049) (lf 1117002667811340360) (lf 35736342700049) (lf 35736342700049)) (node (lf 1414164371814563866) (lf 126455380754476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224209946) (lf 130851011411976) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112711552835717) (lf 3178833) (lf 112711552835717) (lf 112711552835717)) (node (lf 10846928735012479320070) (lf 9150359763266782461976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695649) (lf 8265042165009354391606) (lf 141300197695649) (lf 141300197695649)) (node (lf 1859683) (lf 8560009907512451268628) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 810731505138958360) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020201997) (lf 8634112137980363456536) (lf 3020201997) (lf 3020201997)) (node (lf 1477237857281687560) (lf 112163071557696) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 130857656139978) (lf 96767358402586) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 88520954929289) (lf 1008905281637974068) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 981901273039798300) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 128657222615126) (lf 53331750363153) (lf 53331750363153)) (node (lf 1810621) (lf 8560289140584953397286) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (node (lf 1008894837821472912) (lf 1035945571099918422) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685107373) (lf 7379562419573154644020) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 7305604284502109274124) (lf 14832853205) (lf 14832853205))) (node (node (lf 1695883) (lf 3211615) (lf 1695883) (lf 1695883)) (node (lf 12416589991) (lf 7822239225953552613400) (lf 12416589991) (lf 12416589991)) (node (lf 1728707) (lf 8634040096878999814198) (lf 1728707) (lf 1728707)) (node (lf 15571108004) (lf 7010456384819777716246) (lf 15571108004) (lf 15571108004))) (node (node (lf 99516071190661) (lf 94567060045852) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719403) (lf 864790088797028380) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 9150593972437638709312) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 828753601639006240) (lf 16040943823) (lf 16040943823))) (node (node (lf 102815008776339) (lf 963870384875814966) (lf 102815008776339) (lf 102815008776339)) (node (lf 1499191) (lf 1117015860944044060) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (node (lf 135255903944894) (lf 104465416306736) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1237127) (lf 3309873) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372703) (lf 8486457135990288580660) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195735) (lf 828759097855049740) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 1044931881714614408) (lf 8633941001194523066392) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646725) (lf 109963645616186) (lf 1646725) (lf 1646725)) (node (lf 131407143526599) (lf 891813891356016662) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 47832446984211) (lf 123154362794012) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226791) (lf 1116992771199516700) (lf 12819226791) (lf 12819226791)) (node (lf 1495239061920104460) (lf 9150639012831959007304) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 91270471270436) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305586188) (lf 954865381221548043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015642742935) (lf 102266124582956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 15973417070) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 127557308317776) (lf 155659)) (node (lf 14966579351) (lf 1035933476740448320) (lf 14966579351) (lf 14966579351)) (node (lf 12416622745) (lf 8486457131592242069548) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 12349145096) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1155211) (lf 3506497) (lf 1155211) (lf 1155211)) (node (lf 11611185285) (lf 1008889885857382424) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 102266795671606) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212113) (lf 130851279847436) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10134659219) (lf 100064618266635) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695816810634) (lf 8486457120597125791768) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 127008023044291) (lf 128655343566906) (lf 127008023044291) (lf 127008023044291)) (node (lf 2040041) (lf 6493992588950267789338) (lf 2040041) (lf 2040041))) (node (node (lf 7896026205551422750854) (lf 819754097556504628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 954873077803057180) (lf 3557187603) (lf 3557187603)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 936849888703545382) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3391773) (lf 1335435) (lf 1335435)) (node (lf 87046200935750735069642768) (lf 13691347020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399583387) (lf 6863008549512073887796) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 81373255860236) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11745419427) (lf 7379508360984463310872) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 8486421108292781178934) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892579) (lf 96766955749396) (lf 1892579) (lf 1892579))) (node (node (lf 46732801155093) (lf 900803497418096664) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460059301) (lf 136349643374616) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 8265096213702441074752) (lf 15638077641) (lf 15638077641)) (node (lf 1071985919098699946) (lf 12349292570) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6789122479188201341064) (lf 12080021511) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 169328347742228) (lf 14227767324) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573325) (lf 9150593986731289870426) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249001663) (lf 12349423658) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453030032) (lf 1117010364392734806) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 864795044787683500) (lf 8265006135112823734324) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14832804045) (lf 7010483400919983849484) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (node (lf 15637880999) (lf 8633895965198249279512) (lf 15637880999) (lf 15637880999)) (node (lf 15235342531) (lf 123157516910646) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 7010483406417541988374) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 810731505810817156) (lf 100064618266652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3154468903) (lf 1008905279020367900) (lf 3154468903) (lf 3154468903)) (node (lf 129206509461699) (lf 8633995070778330677320) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 855785095008075808) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 837756402512576650) (lf 1035927978913873974) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11437512784544503578662) (lf 16643981340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619411) (lf 76974940848136) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 122057602613296) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852209157) (lf 3506485) (lf 40133852209157) (lf 40133852209157)) (node (lf 15235113123) (lf 15704580202) (lf 15235113123) (lf 15235113123)) (node (lf 105015911309487) (lf 8043744285419708792884) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321431) (lf 855785093665898508) (lf 15101321431) (lf 15101321431))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 1745029) (lf 112162668904506) (lf 1745029) (lf 1745029)) (node (lf 135805189808295) (lf 104463671476246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546404981246148614) (lf 128651921014812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1450033) (lf 981886979388424220) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 116561923440716) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 96768029491236) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 1008908580172857402) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 8043645201829859950636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647124) (lf 6272631650169745866760) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 108864402407486) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 35736342749213) (lf 1116998269764829248) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184537) (lf 8265105209906579554348) (lf 136902151184537) (lf 136902151184537)) (node (lf 1108003719927611542) (lf 104462731952136) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1155085) (lf 3162439) (lf 1155085) (lf 1155085)) (node (lf 1351813) (lf 1116976278524887064) (lf 1351813) (lf 1351813)) (node (lf 106115691323553) (lf 7822284278442500816950) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 7010456383720266088468) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403111059) (lf 119855827861515) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 8486466127796380549144) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489772093574) (lf 8265042170506912530496) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181459499) (lf 7305658335394219212826) (lf 7181459499) (lf 7181459499))) (node (node (lf 18143619768329) (lf 864790093830291508) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 13422362652) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 126458065109076) (lf 14966972615) (lf 14966972615)) (node (lf 25233924200) (lf 104464745218086) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 106113677910169) (lf 1053958870366240852) (lf 106113677910169) (lf 106113677910169)) (node (lf 102816351084699) (lf 100067638165556) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370723245044590002182) (lf 3359063) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503646887) (lf 8486313005409049673752) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 12349243412) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801122309) (lf 963853892201398296) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318390243469) (lf 864785690750451740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747592) (lf 8043744292016778559552) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 7453376403172240179226) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 1116991672695062580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99517816152213) (lf 14362001436) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 126458870415456) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577847519) (lf 108863060230186) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 1220741) (lf 3326247) (lf 1220741) (lf 1220741)) (node (lf 6644080675) (lf 14630871130) (lf 6644080675) (lf 6644080675)) (node (lf 35738356244511) (lf 7822320306140008218676) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034767) (lf 90169349013516) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 15637815461) (lf 7379535382582227583000) (lf 15637815461) (lf 15637815461)) (node (lf 1646787) (lf 136351656640566) (lf 1646787) (lf 1646787)) (node (lf 65427854647335) (lf 90170020102166) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 954862087049461892) (lf 105562444922908) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7449600047) (lf 1116991671687872540) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 116561655005256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811091) (lf 104464342564896) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 12214255627) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107957927) (lf 9150395803058917769260) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 81372987424776) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 999903583229689918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 29140078338053) (lf 16643981323) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325087) (lf 8265123228703135580212) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1044936278015803404) (lf 14967070935) (lf 14967070935))) (node (node (lf 11879456905) (lf 3408249) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267569981440010) (lf 8633977029991542095896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56629748359235) (lf 116560715481146) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 8191246163922941165590) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 100615582834835) (lf 1138716) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702701) (lf 12482723868) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 123158993305676) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798647) (lf 104464611000356) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 12483354682) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963860) (lf 6494001586253917896712) (lf 120960574963860) (lf 120960574963860)) (node (lf 3178765) (lf 130854635290686) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 981894678989979720) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115739) (lf 9150566939844758159404) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 111059801817096) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 81000833945388945089052676) (lf 3408201) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368103) (lf 7084324427007554584600) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9150449851752004452406) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 828750302298767380) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 14161240211) (lf 83571943637016) (lf 14161240211) (lf 14161240211)) (node (lf 3020251173) (lf 8486511163792654336024) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164155175485482) (lf 93468823470106) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1261025489527668744) (lf 954862086377865268) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282388627) (lf 1035940071326973980) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 140754200477880) (lf 8560181054193896308774) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1409359877) (lf 3293473) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 14228217940) (lf 123705863905425) (lf 123705863905425)) (node (lf 846779546229620890) (lf 8043618184630142189620) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 6125012663782550487052) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 6863008534118911098904) (lf 11879637157) (lf 11879637157)) (node (lf 6644392003) (lf 116560447045686) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 122055723565076) (lf 15772442787) (lf 15772442787))) (node (node (lf 83418980840614172431630340) (lf 1035911486507892760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 792728653582860428) (lf 1035922479140667420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829174300739) (lf 119859653066816) (lf 58829174300739) (lf 58829174300739)) (node (lf 1648378493358686254) (lf 114359544709146) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 50031738724379) (lf 864791193341919286) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 14630469660) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008921229322190992) (lf 136354877866086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140753999085790) (lf 891813893100847152) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 188423) (lf 3309867) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (node (lf 11732412989545260630046) (lf 8265060178308352278580) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909938767) (lf 8191102043237306908684) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5435957261) (lf 3391851) (lf 5435957261) (lf 5435957261)) (node (lf 15637881009) (lf 9150422813661565763608) (lf 15637881009) (lf 15637881009)) (node (lf 14295867593) (lf 8486367067296275890234) (lf 14295867593) (lf 14295867593)) (node (lf 128108608643271) (lf 93468555034646) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 47830433718291) (lf 116557561364508) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 981884780365135900) (lf 16040468655) (lf 16040468655)) (node (lf 5436448843) (lf 8634085142770878251080) (lf 5436448843) (lf 5436448843)) (node (lf 2023651) (lf 127554087092256) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 864793392096739386) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107859607) (lf 7084387488397454164012) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 82472499068936) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 1044946176573243466) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10268844169) (lf 3440955) (lf 10268844169) (lf 10268844169)) (node (lf 1315079680977813508) (lf 819738698689249304) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 8191210129628363997196) (lf 14967038111) (lf 14967038111))) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 102815948431523) (lf 7896125281440327368728) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217785703672605851654) (lf 9150548933142830039098) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 114359276273686) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782161559) (lf 819749693805658123) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686289) (lf 963875879145439260) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 136353133035596) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 114360215797796) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829787) (lf 1116994971229945914) (lf 10805829787) (lf 10805829787)) (node (lf 12953526455) (lf 109962706092076) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 6494019600652427411464) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 8560199086184591867974) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286725) (lf 3326223) (lf 8191291228506517274698) (lf 286725)) (node (lf 12819095707) (lf 981890280943468608) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 7896161321232462676012) (lf 136901614297241) (lf 136901614297241)) (node (lf 12618104419007622332438) (lf 96766150443016) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 221195) (lf 3375425) (lf 221195) (lf 221195)) (node (lf 11611185315) (lf 954846689523630104) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 7084387493895012302902) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 114358605185036) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 7896161310237346398232) (lf 129205167022243) (lf 129205167022243)) (node (lf 118211393167559) (lf 123157785346106) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 7010483408616565243930) (lf 16712016103) (lf 16712016103))) (node (node (lf 7895918115861830975622) (lf 11543085067) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691421747) (lf 12885426204) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 8265123246295321624660) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 96768163708966) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 53330676293657) (lf 954875280248963148) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414162721943142426) (lf 128654404042796) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 8781650052977196253192) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 774698310208405636) (lf 3244369) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10847144907794593103878) (lf 6715425574329711493144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197630113) (lf 109963377180726) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 90169885884436) (lf 7181492323) (lf 7181492323))) (node (node (lf 29139004497941) (lf 819738704125280280) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 126454038577176) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 9150503900445091135552) (lf 14027399367) (lf 14027399367)) (node (lf 130857656139946) (lf 855785094605422618) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 101715631349911) (lf 1008905281906409524) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328347856932) (lf 1008922871206674460) (lf 169328347856932) (lf 169328347856932)) (node (lf 12396576851988690042896) (lf 9150639020528540401750) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17181671612) (lf 7305703380186586021930) (lf 17181671612) (lf 17181671612)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079192) (lf 1035945571368353878) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197))) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (node (lf 11879637129) (lf 8043600154838469885976) (lf 11879637129) (lf 11879637129)) (node (lf 1859779) (lf 117659958689846) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 7305604289999667413014) (lf 1892455) (lf 1892455))) (node (node (lf 117108257235077) (lf 94567328481308) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719399) (lf 900818886352863260) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 126456722931776) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943791) (lf 91270202834976) (lf 16040943791) (lf 16040943791))) (node (node (lf 120407194820755) (lf 981884783385329718) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 1053968763756265500) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107603027) (lf 6493884492663606050824) (lf 6107603027) (lf 6107603027)) (node (lf 2105593) (lf 7674737344151785357360) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1368199) (lf 3375413) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 15435874315) (lf 12013854883) (lf 12013854883)) (node (lf 12953575607) (lf 8634031088580233429044) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195727) (lf 7305703363693911605260) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 1044936279761125512) (lf 105563317338136) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1745101) (lf 9150485882748046737466) (lf 1745101) (lf 1745101)) (node (lf 127008828350631) (lf 936849887629803542) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832447049751) (lf 123154631229468) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452263) (lf 864793387331960860) (lf 16040452263) (lf 16040452263)) (node (lf 14027432139) (lf 136352864600136) (lf 14027432139) (lf 14027432139)) (node (lf 1728691) (lf 828755800930730020) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 963872583899070522) (lf 1302559) (lf 1302559)) (node (lf 135802505322647) (lf 9150422824656682041388) (lf 135802505322647) (lf 135802505322647)) (node (lf 22817710162) (lf 84671522357256) (lf 22817710162) (lf 22817710162)) (node (lf 3547567) (lf 1071984267011932264) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 130855843250256) (lf 286731)) (node (lf 14966841503) (lf 12886007872) (lf 14966841503) (lf 14966841503)) (node (lf 16711622837) (lf 8634031084182186917932) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 999900281473581064) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1269899) (lf 3522881) (lf 1269899) (lf 1269899)) (node (lf 1417381) (lf 1035911484024258584) (lf 1417381) (lf 1417381)) (node (lf 106115691389105) (lf 9150422830154240180278) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212065) (lf 828744804740546580) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 10403094675) (lf 102263641554955) (lf 10403094675) (lf 10403094675)) (node (lf 8633913990596238000266) (lf 8634031073187070640152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7896134315035445444742) (lf 136351925076026) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908937) (lf 828752501724708890) (lf 1908937) (lf 1908937))) (node (node (lf 1253401) (lf 837768495797583924) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 1008916274136809500) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 8634085149367948017748) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161192) (lf 12349390886) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 87046201075363972919820304) (lf 963886877550231636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911276715) (lf 7084369478396991160372) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 5682272791614206427148) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282290339) (lf 7896017195049270280216) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595480224) (lf 112162400469046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925347) (lf 855785094202769428) (lf 1925347) (lf 1925347))) (node (node (lf 29139004465157) (lf 900803497686532120) (lf 29139004465157) (lf 29139004465157)) (node (lf 95119232770189) (lf 810742494416699420) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 8634031095177303195712) (lf 14027399305) (lf 14027399305)) (node (lf 876621) (lf 7305766421785276301338) (lf 876621) (lf 876621))) (node (node (lf 720660063086346376) (lf 12080701492) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447603) (lf 1117009263874179100) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085573321) (lf 126458467762266) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248936159) (lf 1044936280029069354) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 1035947770123173978) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8486367063997741006900) (lf 1564735) (lf 1564735)) (node (lf 1008927827197329612) (lf 7305631306099873546252) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 15637733513) (lf 100065759117336) (lf 15637733513) (lf 15637733513)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 87970996813846) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 954846693886673028) (lf 100064886702108) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228243499) (lf 1035926877187244060) (lf 4228243499) (lf 4228243499)) (node (lf 129207314800843) (lf 112163608428616) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 891813892027105312) (lf 974947) (lf 974947))) (node (node (lf 981871590588432522) (lf 1053942377423388726) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11437512784544503578646) (lf 7822230229749414133804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151171) (lf 8190984947447971807240) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 130853695766576) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9739988966106397196292) (lf 3522869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 15704342539) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911309471) (lf 8486466143189543338036) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025162911) (lf 891813890684928012) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 58827831877675) (lf 7896107267041817853976) (lf 58827831877675) (lf 58827831877675)) (node (lf 954875284611940484) (lf 8043735281518988918842) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 9076870068535266394310) (lf 7453376400973216923670) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84023517546408279848181766) (lf 128652189450268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11215908654132681342992) (lf 1008908577555300380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832771277) (lf 117661435084876) (lf 14832771277) (lf 14832771277)) (node (lf 8121147479) (lf 891813892295540772) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 1008908580441292858) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 22817710100) (lf 6493992579054663139336) (lf 22817710100) (lf 22817710100)) (node (lf 3227913) (lf 111063425695806) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 53328528793629) (lf 1116998270033264704) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622809) (lf 117659287601196) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553853078) (lf 8191210127429340741640) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 42333143965709) (lf 3227975) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744817) (lf 7896071254737473241142) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 84672327663636) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 12013723795) (lf 123154362793995) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 117657945423896) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489704943750) (lf 109964048269376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 91269800181786) (lf 7181262891) (lf 7181262891))) (node (node (lf 18143619751945) (lf 900818890580885556) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 1117002666804314140) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185273) (lf 7453376409769309945894) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 14227767303) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844221098) (lf 9150404814656219037748) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 7305586270103599759372) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1187979) (lf 3408215) (lf 1187979) (lf 1187979)) (node (lf 127005875298467) (lf 8633886957998994522136) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 104463537258516) (lf 15504007363) (lf 15504007363))) (node (node (lf 83417800140907063963435012) (lf 981868290710913048) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511117) (lf 900814488306286620) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 117660629778496) (lf 1663051) (lf 1663051)) (node (lf 61030076833871) (lf 7674737332057157451802) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 828750302635262088) (lf 1116991672963498036) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 103916265447573) (lf 1117010363385823260) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229322191048) (lf 128657893703776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577847487) (lf 8560181056392919564330) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1351813) (lf 3162411) (lf 1351813) (lf 1351813)) (node (lf 2886000675) (lf 1117012563415990362) (lf 2886000675) (lf 2886000675)) (node (lf 35738356211759) (lf 8043681235024925491252) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 828753600296828940) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1140957193) (lf 3359079) (lf 1140957193) (lf 1140957193)) (node (lf 12416491657) (lf 7822257240352062128152) (lf 12416491657) (lf 12416491657)) (node (lf 14295867587) (lf 7822284280641524072506) (lf 14295867587) (lf 14295867587)) (node (lf 108203214782563847118798918) (lf 7305658333195195957270) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 954862087250813060) (lf 109960223064092) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11879702699) (lf 837769590141796380) (lf 11879702699) (lf 11879702699)) (node (lf 8634058123378647646346) (lf 9150539933640156676168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 108862389141536) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 12214951990) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 7527091331768779194412) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 936857586492899398) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205143287027277830) (lf 3522871) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773132750418740527108) (lf 16644137080) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 8486484157588052852788) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 1071957875780075532) (lf 14967070927) (lf 14967070927))) (node (node (lf 14026940553) (lf 3424633) (lf 14026940553) (lf 14026940553)) (node (lf 96218878664867) (lf 109961363914776) (lf 96218878664867) (lf 96218878664867)) (node (lf 47834058006599) (lf 9150539925943575281722) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266164902) (lf 8560181045397803286550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118207768879251) (lf 136348502523932) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 1116994970222805020) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465227) (lf 126457528238156) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 7674737337554715590692) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 12482723851) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 7527172396562072010796) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 828753600028393480) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7674755370644922777670) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 1035937874518523976) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 8634085127377715462188) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 114358336749576) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239724199971) (lf 7822194189957278826520) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115557105825) (lf 7822320307239519846454) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005126304) (lf 7010483405318030360596) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7748434236364146507923) (lf 83572212072472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 8634085116382599184408) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 8043699256020504772672) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962059) (lf 8560054946807259938842) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88520954929301) (lf 963869285364187188) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 1053954470104891420) (lf 12550824099) (lf 12550824099)) (node (lf 53331750412365) (lf 9150566962934502342742) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905708339384) (lf 114360350015526) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483101701) (lf 3326241) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 1117009264881107028) (lf 123708011454617) (lf 123708011454617)) (node (lf 855786745484361882) (lf 8264979113515059462196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 6272586616372495335436) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (node (lf 12416508069) (lf 7084369463003828371480) (lf 12416508069) (lf 12416508069)) (node (lf 11880144581317376917571) (lf 9150539923744552026166) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1908963) (lf 127553281785876) (lf 1908963) (lf 1908963))) (node (node (lf 99516071190675) (lf 10201653272) (lf 99516071190675) (lf 99516071190675)) (node (lf 846773498580123788) (lf 1053936877918584860) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 58829979639883) (lf 9150566950839874437184) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943847) (lf 122056126218266) (lf 16040943847) (lf 16040943847))) (node (node (lf 85231410240267290920763402) (lf 900819990092513334) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 828761849185206420) (lf 1035951066443415580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322158224) (lf 136355146301546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140753999085758) (lf 936849889374634032) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 319495) (lf 3178801) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 15033171979) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405495) (lf 112162266251316) (lf 106115691405495) (lf 106115691405495)) (node (lf 105784551419033653416149022) (lf 828755799320117260) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 2214731785) (lf 3244399) (lf 2214731785) (lf 2214731785)) (node (lf 15637815433) (lf 7379562404179991855128) (lf 15637815433) (lf 15637815433)) (node (lf 1679561) (lf 105565599039546) (lf 1679561) (lf 1679561)) (node (lf 131407277777095) (lf 7305703369191469744150) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 30238650343447) (lf 117656804573212) (lf 30238650343447) (lf 30238650343447)) (node (lf 11745452199) (lf 1008906378532012060) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 123158724870216) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 130852622024736) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635348) (lf 864793392365174842) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802102669463) (lf 7527109346167288709164) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569923) (lf 8191029983444245594120) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 13960151120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490135177) (lf 3506491) (lf 13490135177) (lf 13490135177)) (node (lf 1315079681447600132) (lf 837753097467166744) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 35738356162593) (lf 126455917625396) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 7674737324360576057356) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204227498147) (lf 8043699234030272217112) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821735768226848774) (lf 8265123232001670463546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598311496) (lf 122055857782806) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 100615985488019) (lf 819749699509993516) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766673) (lf 981890277923356700) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 8486466160781729382484) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 122056797306916) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829783) (lf 1116994970222805003) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719513) (lf 8265060173910305767468) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232641372183) (lf 828755799051681800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 114362497499206) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 548869) (lf 3178773) (lf 122059347443786) (lf 548869)) (node (lf 14966579355) (lf 981890281211904064) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 8043735273822407524396) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 855785093397463048) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 352267) (lf 3408193) (lf 352267) (lf 352267)) (node (lf 12148056227) (lf 963853888912588824) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 7822257256844736544822) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 122055186694156) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 3422740499) (lf 83571943604235) (lf 3422740499) (lf 3422740499)) (node (lf 6862972516324592599178) (lf 8043735262827291246616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023060679) (lf 9150593969139103825978) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 7305631313796454940698) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026202252887867526) (lf 11543863340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959857203) (lf 1116998268757737500) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 53330676293649) (lf 13691314252) (lf 53330676293649) (lf 53330676293649)) (node (lf 105016045559979) (lf 9150638997438796218412) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765570287405265141786) (lf 828743704692031500) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 918813498284261508) (lf 3342673) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 10847144912192639614982) (lf 6862999526919656341528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7121298999747529801888) (lf 9150485880549023481910) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913024067) (lf 91269397528596) (lf 6913024067) (lf 6913024067))) (node (node (lf 46731190542357) (lf 837753102634795032) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915728511147) (lf 128653061865496) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 7896161332227578953792) (lf 15638012103) (lf 15638012103)) (node (lf 130857655943338) (lf 891813891624452122) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 88520954912905) (lf 1035926879402246196) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856916) (lf 1035944469373550620) (lf 169328347856916) (lf 169328347856916)) (node (lf 12396644407632502292496) (lf 136353804124246) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17249001711) (lf 96768432144426) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079184) (lf 14362402902) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 84671790792716) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (node (lf 15637815463) (lf 8264961083723387158552) (lf 15637815463) (lf 15637815463)) (node (lf 13624729795) (lf 119858981978166) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482311) (lf 84672461881366) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 117110136316053) (lf 98965106622492) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 954862082686615580) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 128655746220096) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911055) (lf 828755800662294560) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073901723) (lf 981884783653765174) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 15435874332) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 828739306377019400) (lf 5704933443) (lf 5704933443)) (node (lf 2105569) (lf 108863462883376) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1630343) (lf 3391797) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 15436177510) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 7674638245168773726220) (lf 15101321435) (lf 15101321435))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 1044936280432230536) (lf 9150449835259330035736) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295867525) (lf 7822338323837052616762) (lf 14295867525) (lf 14295867525)) (node (lf 135805726941383) (lf 12349259798) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84022336846697872777953286) (lf 126452897726492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040583343) (lf 918836583665713180) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 8043735291414593568844) (lf 114912724082829) (lf 114912724082829)) (node (lf 135255098540210) (lf 93469494558756) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214846491) (lf 981886982408585274) (lf 2214846491) (lf 2214846491)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647124) (lf 828750301493461000) (lf 186922681647124) (lf 186922681647124)) (node (lf 3383707) (lf 7453376422963449479230) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3162391) (lf 127558247841886) (lf 548875)) (node (lf 8191210140627843104918) (lf 12885426187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526425) (lf 116559775957036) (lf 12953526425) (lf 12953526425)) (node (lf 999917328870719638) (lf 1044936277747367944) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1400971) (lf 3547567) (lf 1400971) (lf 1400971)) (node (lf 12148056197) (lf 1053925882802176024) (lf 12148056197) (lf 12148056197)) (node (lf 106115691389089) (lf 7379562420672666271798) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 82473304375316) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12013707411) (lf 116557292929035) (lf 12013707411) (lf 12013707411)) (node (lf 8633913991695749628042) (lf 116558433779736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8486430125394151096454) (lf 7527172407557188288576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 90170288537626) (lf 16712016073) (lf 16712016073))) (node (node (lf 18143619768341) (lf 837768496066019380) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 1035937872303685660) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 999900283486847014) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 981901276059746388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 105015911276699) (lf 8264961099116549947444) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 6051207673089068548108) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 12282355879) (lf 8043591147639215128600) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 9150503894947532996662) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859779) (lf 891813891221798932) (lf 1859779) (lf 1859779))) (node (node (lf 46731190509573) (lf 954846692946640920) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915460059277) (lf 819749693805658140) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012041) (lf 116561118134336) (lf 15638012041) (lf 15638012041)) (node (lf 876589) (lf 104463939911706) (lf 876589) (lf 876589))) (node (node (lf 828750302635278484) (lf 12080021515) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973740181) (lf 981902372551442460) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 128657491050586) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936127) (lf 7453376411968333201450) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1155205) (lf 3260711) (lf 1155205) (lf 1155205)) (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244535) (lf 105565196386356) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 87970325725196) (lf 1826911) (lf 1826911))) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (node (lf 12416589989) (lf 9150404799263056248856) (lf 12416589989) (lf 12416589989)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 6272631657866327261206) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 954862087250813074) (lf 102263641554972) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243495) (lf 1053941275965161500) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 9150503904843137646664) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 936849888300892192) (lf 974931) (lf 974931))) (node (node (lf 981886983952621706) (lf 1053942377691824182) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11437512780695877238806) (lf 7896017206044386557996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430150867) (lf 5903624711100845686792) (lf 14430150867) (lf 14430150867)) (node (lf 17248821441) (lf 891817192172601406) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 15704612970) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 117659824472116) (lf 12819325111) (lf 12819325111)) (node (lf 15101321423) (lf 936849886958714892) (lf 15101321423) (lf 15101321423))) (node (node (lf 14026940557) (lf 3252619) (lf 14026940557) (lf 14026940557)) (node (lf 90067113590792198824411146) (lf 8043681219631762702360) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7674737329858134196246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517546408279781031942) (lf 1105948) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1369121227842879504) (lf 1035930175722176540) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432077) (lf 119860458373196) (lf 14027432077) (lf 14027432077)) (node (lf 8121147447) (lf 936849888569327652) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 1035930177937129530) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 8633941012189639344172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 828752500516749320) (lf 14295916693) (lf 14295916693)) (node (lf 3260681) (lf 114361960628286) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293663) (lf 954873081225707592) (lf 53330676293663) (lf 53330676293663)) (node (lf 9150449853405433594008) (lf 9150548925446248644652) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217805837) (lf 3293511) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185285) (lf 6715389545532692463640) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744801) (lf 8043645207327418089526) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564942032) (lf 6051252713483388846100) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14161207443) (lf 1105931) (lf 14161207443) (lf 14161207443)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 8191102050933888303130) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1261025489527685140) (lf 954862086109429812) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12550856883) (lf 954875276826345500) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 128657088397396) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477928) (lf 7674737338654227218470) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 14228185172) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844221082) (lf 7084387492795500675124) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 7674521151578461880332) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570617411) (lf 8486457137089800208438) (lf 5570617411) (lf 5570617411)) (node (lf 15504007331) (lf 108861583835156) (lf 15504007331) (lf 15504007331))) (node (node (lf 83418980732527781374738436) (lf 1008889888475185176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915460010125) (lf 954857684640038940) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 9150548936441364922432) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 108861986488346) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269787) (lf 837769595309211702) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 1008926169741606940) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 136354475212896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577716415) (lf 8560199070791429079082) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 3422871587) (lf 1117012563684425818) (lf 3422871587) (lf 3422871587)) (node (lf 35738356211743) (lf 109963242962996) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690001999) (lf 7305658327697637818380) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 2214731789) (lf 3457383) (lf 2214731789) (lf 2214731789)) (node (lf 15637880997) (lf 8264979098121896673304) (lf 15637880997) (lf 15637880997)) (node (lf 1679555) (lf 8043645209526441345082) (lf 1679555) (lf 1679555)) (node (lf 108203214782563847118798886) (lf 91269531746326) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1237015) (lf 109960491499548) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 900819985864507420) (lf 11879702695) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 9150548940839411433544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 114359947362336) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 1116992772206690358) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698602707) (lf 828744803935240200) (lf 14698602707) (lf 14698602707)) (node (lf 3227907) (lf 13289062470) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10268778629) (lf 3359035) (lf 10268778629) (lf 10268778629)) (node (lf 1315079681447600162) (lf 774702701744455704) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 12819292319) (lf 119858847760436) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 7305766414088694906892) (lf 14967070879) (lf 14967070879))) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 56630151028807) (lf 8043744288718243676218) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 111060741341206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 100615985504407) (lf 136348770959388) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953460911) (lf 900825483422728220) (lf 12953460911) (lf 12953460911)) (node (lf 5436465223) (lf 128656551526476) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 108862657576996) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 12483387450) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 7822320301741961707564) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 91268592222216) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 111063962566726) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 13422878792) (lf 53328528777233) (lf 53328528777233)) (node (lf 1414164371814629418) (lf 123156845821996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 122054918258696) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 95117487743109) (lf 3490121) (lf 95117487743109) (lf 95117487743109)) (node (lf 56628540137507) (lf 8043555118842196099096) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115288670369) (lf 7896107283534492270646) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564843680) (lf 7674566191972782178324) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1220629) (lf 774702707851493400) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (node (lf 57729796874249) (lf 8486421113790339317824) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 828759098794573850) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84122774184073) (lf 981883683873701940) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 13690830876) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 123159664394326) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105565) (lf 122056931524646) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 981902375571374166) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559227) (lf 102266661453876) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 828747003226963980) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1302667) (lf 3440987) (lf 1302667) (lf 1302667)) (node (lf 11208532105) (lf 7379517368183718068248) (lf 11208532105) (lf 11208532105)) (node (lf 1630403) (lf 8043744286519220420662) (lf 1630403) (lf 1630403)) (node (lf 1859749) (lf 5903651740395191353366) (lf 1859749) (lf 1859749))) (node (node (lf 117108257235091) (lf 1116976279532273688) (lf 117108257235091) (lf 117108257235091)) (node (lf 846771849111306380) (lf 11543085084) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455107) (lf 8634085138372831739968) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 828752502127362080) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590831888008332066826) (lf 918834384642424843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846776247694688404) (lf 1053965465221333020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1008921229187940496) (lf 6051162634893771505672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753998954686) (lf 12349472816) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 581639) (lf 3211569) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 1117015861950873696) (lf 12013838499) (lf 12013838499)) (node (lf 12953575611) (lf 8043735278220454035508) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393488019486) (lf 7305676342096147333132) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 15637880969) (lf 7822284261949826400280) (lf 15637880969) (lf 15637880969)) (node (lf 1745097) (lf 9150449853951027707962) (lf 1745097) (lf 1745097)) (node (lf 135805324288199) (lf 96767089967126) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 47830836387863) (lf 119855827861532) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 1035927976698888220) (lf 12819226795) (lf 12819226795)) (node (lf 5167996941) (lf 9150593976835685220424) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635340) (lf 918836583665713163) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015642841239) (lf 7822257251347178405932) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 6493947543058389352456) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 14899675230) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7379382255801213173892) (lf 3277119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185315) (lf 864774695634042904) (lf 11611185315) (lf 11611185315)) (node (lf 175926223028272) (lf 128654940913716) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 8486421091800106762264) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217821735768159698950) (lf 119859250413626) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 127553416003606) (lf 16712016103) (lf 16712016103))) (node (node (lf 118209782145171) (lf 837764092583575559) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460881) (lf 1008911876090232860) (lf 12953460881) (lf 12953460881)) (node (lf 6375989323) (lf 8634040113371674230868) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 127554355527716) (lf 2023655) (lf 2023655))) (node (node (lf 12819112095) (lf 1116994971498381370) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184567) (lf 8633995055385167888428) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 93467615510536) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 122059079008326) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286727) (lf 3195157) (lf 122059750096976) (lf 286727)) (node (lf 12819095703) (lf 1008911878707740736) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 8265096202707324796972) (lf 106115288703129) (lf 106115288703129)) (node (lf 122609976631447) (lf 891813890416492552) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 614411) (lf 3440961) (lf 614411) (lf 614411)) (node (lf 12148121765) (lf 981868287690506264) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 8264979114614571089974) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556703776) (lf 127552744914956) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 5570224147) (lf 9059926027) (lf 5570224147) (lf 5570224147)) (node (lf 8633859947400709554314) (lf 8265096191712208519192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211393151171) (lf 126456320278586) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016073) (lf 87971265249306) (lf 16712016073) (lf 16712016073))) (node (node (lf 7896026205551489900678) (lf 819754097288069172) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 918844280247222300) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 891813892429758502) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204363) (lf 3375389) (lf 1204363) (lf 1204363)) (node (lf 87045020344130017658339344) (lf 13690830859) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559963) (lf 136350985551916) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 7010429357724455305228) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 7084360455804573614104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9445602264933595545776) (lf 8043699250522946633782) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181459523) (lf 93468420816916) (lf 7181459523) (lf 7181459523))) (node (node (lf 29138736029701) (lf 864774700399067160) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318390292621) (lf 9150638986443679940632) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 8043735284817523802176) (lf 13490512009) (lf 13490512009)) (node (lf 129207784521898) (lf 936849887898239002) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 101715631349909) (lf 1053941278180196404) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387137825643986964) (lf 1053958868151468060) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396644407632502259728) (lf 123159932829786) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249001695) (lf 891813892698193962) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 8265006124671624741008) (lf 14362435670) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12685058221) (lf 8043645206227906461748) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 828750301761896460) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (node (lf 12416508041) (lf 8486322012608304431128) (lf 12416508041) (lf 12416508041)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 828750302432985110) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283269) (lf 98965375057948) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449485359) (lf 981883680853491740) (lf 7449485359) (lf 7449485359)) (node (lf 129207314784459) (lf 136352327729216) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 96767761055776) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868947) (lf 1008906381149601846) (lf 120409073868947) (lf 120409073868947)) (node (lf 65424633159703) (lf 15704342556) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 7010393326728413020168) (lf 5704933395) (lf 5704933395)) (node (lf 2105537) (lf 114361021104176) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 12953575583) (lf 9150539922645040398388) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 96766418878476) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432214152) (lf 7527172385566955733016) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1679493) (lf 8265060181606887161914) (lf 1679493) (lf 1679493)) (node (lf 131407143297191) (lf 1044936278686892054) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517438318590189256710) (lf 126453166161948) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 954865381221548060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832738507) (lf 8265096220299510841420) (lf 14832738507) (lf 14832738507)) (node (lf 2023543) (lf 7010555471708161441828) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 981886979388424203) (lf 2214846487) (lf 2214846487)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647124) (lf 87970057289736) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 7674737351848366751806) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 1116998268757737479) (lf 1318945) (lf 1318945)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553951382) (lf 1071957875511640072) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1663115) (lf 3457347) (lf 1663115) (lf 1663115)) (node (lf 1482917) (lf 10200776728) (lf 1482917) (lf 1482917)) (node (lf 141300197744825) (lf 7527136373262611120182) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025113761) (lf 828747003763834900) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161191059) (lf 117656804573195) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 7896107289032050409536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 828753601236353050) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 864790093561856052) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 1053952271081603100) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7305766428382346068006) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972785569808) (lf 1035944471588290644) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 105015911211163) (lf 8486322028001467220020) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (node (lf 15503581351) (lf 8264952076524132401176) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 7896161326730020814902) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859747) (lf 936849887495585812) (lf 1859747) (lf 1859747))) (node (node (lf 46732801187861) (lf 954846693215076376) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915728511141) (lf 837764092583575580) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 9150539929242110165056) (lf 128107132035209) (lf 128107132035209)) (node (lf 630829) (lf 8191210137324945391642) (lf 630829) (lf 630829))) (node (node (lf 828746454143238280) (lf 12080734260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996995733) (lf 1053959967663112220) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556881) (lf 136354072559706) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248805055) (lf 7674737340853250474026) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 14630469643) (lf 2885984291) (lf 2885984291)) (node (lf 35738356244527) (lf 9150449850652492824628) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 828752500785184780) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7600842271574581133446) (lf 3514795) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879620745) (lf 7084387477402337886232) (lf 11879620745) (lf 11879620745)) (node (lf 14295834819) (lf 128655075131446) (lf 14295834819) (lf 14295834819)) (node (lf 61029808136231) (lf 6493992586751244533782) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230218758660702340) (lf 102263909990428) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 12080021532) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 8265096218100487585864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 12349341728) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 12214919222) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091763) (lf 98967589650476) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 828743704423596040) (lf 14698586323) (lf 14698586323)) (node (lf 3162371) (lf 12752191550) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205138888510980100) (lf 3408183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140078338083) (lf 16644104312) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325103) (lf 9150548929844295155764) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 12349177868) (lf 15101321375) (lf 15101321375))) (node (node (lf 10805715081) (lf 3375481) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 8265042148516679974936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47833655337027) (lf 8634031091878768312378) (lf 47833655337027) (lf 47833655337027)) (node (lf 8781695141208057757862) (lf 108861718052886) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 87421443301523) (lf 229387) (lf 87421443301523) (lf 87421443301523)) (node (lf 1369129474381430800) (lf 1053944574500093980) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832738445) (lf 8634085144969901506636) (lf 14832738445) (lf 14832738445)) (node (lf 7986798679) (lf 12349374500) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 1053944574500093963) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 105564659515436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803989) (lf 90169080578056) (lf 14832803989) (lf 14832803989)) (node (lf 3293449) (lf 122058542137406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 1106053) (lf 1106053)) (node (lf 18143888220177) (lf 963880280480464968) (lf 18143888220177) (lf 18143888220177)) (node (lf 1531963) (lf 119858310889516) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 6862963498122637312024) (lf 12148056197) (lf 12148056197)) (node (lf 106115557171377) (lf 105565330604086) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714698912) (lf 6125039689778361270292) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 12013756563) (lf 136348502523915) (lf 12013756563) (lf 12013756563)) (node (lf 24741897609229) (lf 9150566928849641881624) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874311) (lf 7822338327135587500096) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 828755800259641370) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1261025489527685128) (lf 954862082686615563) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12282388643) (lf 1008918473160097820) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315186360) (lf 108862791794726) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 872488965) (lf 3277089) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 14227767307) (lf 106113677861009) (lf 106113677861009)) (node (lf 855787295844155546) (lf 7822257255745224917044) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 82472767504396) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 9150395792063801491480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6644359235) (lf 8634031089679745056822) (lf 6644359235) (lf 6644359235)) (node (lf 15772442819) (lf 114359142055956) (lf 15772442819) (lf 15772442819))) (node (node (lf 83418980840616371656237074) (lf 1035911486239457304) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 846773498580123812) (lf 963864884028997660) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 50033081278531) (lf 8265123235300205346880) (lf 50033081278531) (lf 50033081278531)) (node (lf 13503516619794991923246) (lf 8560181047596826542106) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50029859676187) (lf 864791193073483830) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163571364) (lf 1053962166686400540) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 941365585509941392) (lf 128658296356966) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040845503) (lf 127554758180906) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 73735) (lf 3244331) (lf 73735) (lf 73735)) (node (lf 6644097059) (lf 1035951068658057312) (lf 6644097059) (lf 6644097059)) (node (lf 34638576148511) (lf 8043699249423435006004) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690001951) (lf 91268860657676) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 102264782405656) (lf 12416589961) (lf 12416589961)) (node (lf 1745091) (lf 8265006138411358617658) (lf 1745091) (lf 1745091)) (node (lf 108203214755541699262988326) (lf 6494019608349008805910) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 30238247673875) (lf 116557292929052) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 954863182198259740) (lf 12819243183) (lf 12819243183)) (node (lf 1679437) (lf 9150566955237920948296) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 122056528871456) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 15944730714125) (lf 1116992772475125814) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091735) (lf 9150404810258172526636) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134467) (lf 7305586267904576503816) (lf 14430134467) (lf 14430134467)) (node (lf 3252619) (lf 13557497930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004101) (lf 3391803) (lf 13490004101) (lf 13490004101)) (node (lf 1315075282931302404) (lf 810731499300290584) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7084410014100092207262) (lf 9150566944242804670516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967038159) (lf 104463000387596) (lf 14967038159) (lf 14967038159))) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (node (lf 129204361732267) (lf 7822338305145354944536) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630687899719) (lf 117660227125306) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 8191264178321450680342) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 819749699241558060) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953460909) (lf 954868679756480540) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 8560181053094384680996) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858207) (lf 1116994970222804999) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 8633977040986658373676) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641470487) (lf 8191102041038283653128) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 8191264204709729747014) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 13422911560) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814629402) (lf 9150593961442522431532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 127552476479496) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540203047) (lf 94568200896536) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197695665) (lf 8043681236124437119030) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214430625952) (lf 87970862596116) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 29139004465171) (lf 810731504870522904) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288702989) (lf 9150593950447406153752) (lf 3288702989) (lf 3288702989)) (node (lf 1477237857751474246) (lf 8633995066380284166208) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 131407411765419) (lf 7305703371390492999706) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 101715094462613) (lf 981883680853491723) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 963886874261880860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 126458199326806) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105533) (lf 130853024677926) (lf 2105533) (lf 2105533)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745617040) (lf 1008923973335646294) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12685107381) (lf 9150422829054728552500) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 7010456379322219577356) (lf 15101305051) (lf 15101305051))) (node (node (lf 1433739) (lf 3490139) (lf 1433739) (lf 1433739)) (node (lf 15637733541) (lf 7527091320773662916632) (lf 15637733541) (lf 15637733541)) (node (lf 1663171) (lf 8486466144289054965814) (lf 1663171) (lf 1663171)) (node (lf 1908901) (lf 828747003898052630) (lf 1908901) (lf 1908901))) (node (node (lf 117110136283283) (lf 1116976279800709144) (lf 117110136283283) (lf 117110136283283)) (node (lf 846773498580074636) (lf 1116987273641295900) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410416455883) (lf 123158187999296) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 90170691190816) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 954863185621057590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846777897163456660) (lf 15033171996) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 6124949611188743929864) (lf 1728595) (lf 1728595)) (node (lf 140753462083774) (lf 7305766433879904206896) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1122439) (lf 3244337) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 1117015862219309152) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8265096207105371308084) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913148743045081579550) (lf 93467883945996) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (node (lf 828759099600830600) (lf 7896071238244798824472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295834757) (lf 7896107285733515526202) (lf 14295834757) (lf 14295834757)) (node (lf 128108608413863) (lf 855785094336987158) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 47832447000599) (lf 119856096296988) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452267) (lf 12214255644) (lf 16040452267) (lf 16040452267)) (node (lf 5436448781) (lf 128656283091016) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795))) (node (node (lf 1279038238836817932) (lf 954865384644313146) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100617327796375) (lf 8264979109117012951084) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 828747002958528520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3449251) (lf 15570763880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 3309887) (lf 1138699) (lf 1138699)) (node (lf 12148056227) (lf 900803493189877784) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028256) (lf 9150639001836842729524) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 8560181039900245147660) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 112160387203096) (lf 129204361715875) (lf 129204361715875)) (node (lf 113812943986883) (lf 9150566947541339553850) (lf 113812943986883) (lf 113812943986883)) (node (lf 15638257865) (lf 130851950936086) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782210711) (lf 837764092583575563) (lf 118209782210711) (lf 118209782210711)) (node (lf 864788446912544912) (lf 1035933474257109020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989319) (lf 117661971955796) (lf 6375989319) (lf 6375989319)) (node (lf 2023639) (lf 130852890460196) (lf 2023639) (lf 2023639))) (node (node (lf 14966595743) (lf 954868683179196480) (lf 14966595743) (lf 14966595743)) (node (lf 12416639129) (lf 112161729380396) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856248672326) (lf 7305703361494888349704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260687) (lf 127556637229126) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p35803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f441051698b1215c2427c08101ae0c6c01f80968fb300543ec884ea2cf03fc0c68164a2cb1a642dd5163821600ca86fc1fb019d40be023902e8163437c05842a380b60a8a3ffc7ff0161458607c915f8b0e033a449c893013545761ba80ce90172374405515b91221f9a8acc3ff07d1438e1a490e2a2af02341a980cea2ab03d41205101816244040b34555811e15521aac06306aa033a8a9c3c5001d454601b809aa29f1fac42b514b8ae6015c259914aa29b015c8a5c51909f11f5e06e857f0d961f5a450c8a10b45200e40180b0a293015c0c881668faf146c02b87d68ff31fe40584bd988362f6286fd0df06dd439e87382a290fb21f405848e5920223943ab514780ae451a039c05700e5451e01d806aa21b064406d8343001d43c602b90fa801f015c88688c3109e0a84007800321e1443602b87ef102a443243ec7ff11ba21f28a2c811104943ce00a80b121e61f4a44bc881112d224e44980b08ff71fec0585143969a120a8a0d123044d44fe02b80d3012e01b489ec7eb0fe944ee081816485db106c17651158b92193c30f4c63810a0bb243bc90110ed216640888348fef216446187f686630224075833122292d364798886956744e45598c63024a2d3289cd139024604a45d35139961604bc54647d991861f6289bc5c321ad1f863f088aca15b16f434148bb920222ea43ad0ad10e923ce47a88f29003200405848a9920222a289ac18d074941ae1c283a490a7214c835836a8fcb11f43f28874a2670ae41f45131a1860e8a897c385074544b61c2841f10ea240c477878ca257162406747db81ce1f6a894c061040e0f5c0c0511f870a447a893c2ef016243cc42a512591fa214a425c8ed1095448e41a87eb91da1faa88cc05b2231448602c80b1220205b288fc3a32146107a88ec90310e9446e861878ca0bf011482f5119807201aa88bc385218b43143c647f391fe1fca870d0e106d9445602580a2a21f23fc42a50ff80b6443a449c7f911fa1fc2423c0d706360db23edc0890086028a3e8c847109e1f443ed87e7112a43fa3fec7fd01611f5e05887f90ffa1f443eb87e7112643fe87f806ea22723b44495111909e230c44a510f84a60a8a886c06b00020592885c09706d644263f9910791fe2172882c08f2207160c067505da0ba02c2408c8ed1021440640888ed0ff941763ff905d02c921863ed8860a1ff001427c480d91fa203287ec0590076036c0c890fb80d6437605890dd0fcd43b68768846a1f307b40b250f786c20fb287ac8fd108d208e47f8822912323f444850f391fe1fea0e6c08b0399213608481809027204c46e884ca1e3059403590ef901a43b647e87e6a1d720cc403c8ff100d439604690e4a0ab023c82a50e98fb6213a46cc90111b1439e42780b10fb62002872c35d0611438e12982a0a1c302c486fc85b21bb23f43fc50db851e41c20e8c08b03a121ce2c886948fc71f8c43950a3a14621d286cc26304ca1d9286bc5e521ab22b43c787e18fc223e2869c0790361434610d8682a19f05e41f650cd8ed21be43c550cb8372076a864c8ad070a1f8443483a4a18f04740d55095a12a21d2862c3a5218723c4432c90110c94306478878e8fbf23cc3ef888708f942fe2e085e4a17b1dbc27b85fea1770e341dc50b98fc2233434150b78eaa0e92441c25f00651f963f28882a16b23343f090b3911211fa858c5c30c3d42be111847ea15b1f94441847ea15711fc1e590a9910621b6481886ca14f087c23f50a58b92187a433c86708fe1f7c44350a39206218a850c3830749427e03d8530a13b190c3d1509b82be0f2a473c8e70ead426641588ab91ea22aa40ec7e11039425e45388b9920622e284ac90311dd424e3ef88710795424645388b1920622c2847c435086e0e6c183508d9056422e47a8866a11309a41af8306a10f1dcc0af8600a10b0d74182508386b60c1a840c78b20ff1a042dec8f311ea232a2d9c5b3017616f283ec5c10bc541ee00d802f09d541e612e825b087141de12d8329060941d622e8434a0e70ec408681488c2713143095071880a41be22183b6a0db386c28b8e14a0d723f442d5069888210e23cdc7750f35419e3e39065888a1e8a831c0bb01960902830c0650a1a1e0c285505f80be03bc0d2807ca0bb237440946dd8a1a1b6436e8764a0b710fc1c783b6a0b30304063803284bf097412f8764a0af01942c5850aa0ab16342aa5053984e1104685505181de07ec0d0823ea09f1654067504d821e177a825c6470ae141263ac875f0c1d411e2c3904583fe19ea3bbc7770f35410e07781fb03420902820c1090295092605a80c30489090e12480b7048533765f8844119b940fe3ba8798a07b1a3c81dc5870b7540e60648244a06f126c81ac0f506fd184e047858b0a9d1836309875b0c191a4e34986910f451a3634686890f4540ce0ff823f04821f3434587a2a063183c30687830a4540b604784bf2059148e2c280650a4612f4286502f80be03cc295807ca05b158c2c1854ea057175c2ec8763052f0edc14b8285006540a61308304a04f191c3d150258ec61d6c1ff82b107d916ae2d585b1019d408e3b5878ea04304640e5501f8eda1e3a80ec5d10ba600ca80dd01b0e5a0a3c63e501b85160a3c5e750198716113420e501784c20d6c15b50158c9e404e2e4861ca023167c807c4f70a3d) (ReplayFast.packedGroup 6 0x17342f8523188861e8a917c38d077548b643c908b20d548ae3c3817907d548a617e9068a44f193431b5225915621e2911c6ab0e41488632185470c69487e4648680a43b1e1c0bc860ea4370e041d252198d5e00ca90bc8c9119622a447985e50e9a1e3a90ad2110749484e35786ad006548463a7878ea41f173c31a520d841e1a62905c4410f4548263b5878f240f2d3423f520586ca1d22901c12f03bd480614783b6a3ff112c23f51fda23a209a8fdc2fd0e4547e635586c0a3ef0bf421951f5870a108a8f9c377094d47c6041808123df087c0ee51138b1e1d2244ac5c30c451ff63bf87c08017016c44a911321d21ff400582a2a3db022407480cea3d7190c31d51e9809a02928f3c4bf0aa9467e07b919ea3cb037c06980dd1cc9456e27c915b00dd478e0ff80f722bd478601e805901aa477c47087f1901a1fc28efc1d9012d47763588720a3b7010c05251d986b216243a451d7811619b433280cf23ab00840e5512d8baa18d288fc20102220722821d0430342474c0c147378c5e4082363c6c70e6d1a7634e879d0d2d43fe100819f0301213623d81e9109922d61ff818885e307cc1e28164827344b41a4825300ae021401c911901fe1f9c3f487cf21ea449440390e321fe0bc43b883c3078a1a9488f841f027221e42e288b4a3a7175431f86610c6947460d98180a39f042c8e6c1f90391472e25e8609231945ae0e481cd023218d2801c6b922d53fde36688e49fe73fdc2bb857f1fe53fde80185751fed472619987a2a38f1e043dc44c98cd21a52263c4c9098e1d92409c3c5208e204c15051c591ea0a8a8e1c273108a20528e0d10d09d5128e251849b0f4546fe45a88bd0c3946f62e1861ca377025c3978098a1db09348a390ed054146e63ac8796a36f0e341db51b58b22144a8d9c5250a1946c60308207019d46be24b87a2a35b1dfc3e286690f7946ae89e8098a353067c0a451a7841206028d2c7410f71437e03090dea347034c8d0c03700d5467e3478244a33b1f1c3dd519b8c921e8a8ccc35704164582827c20b209d215e12782ef10ae09da8cbc14b02a604341db5195821206228b7c20700c245ba8c9c22901321fcc4195191806e0754426488f87c60f743b244bb8976223a827c365209d463e8918228a31b1644285518b870a10728c4c6490be1461e2c2850aa30b083c0d5448f891e1e8a8c1c4bd09d52016406880491431fe4450514582ce45140de5167a2ce11da8c0c6ab0e4d45fe25e8512a2fb105c23b517b8b2645e625e850ca25b03741a08311225945de3ba8794a2eb11dc3bf916786ca1ee28a8c77f0f7145360848180916f22dc3ab51498fd601aa89fc1e503a600e4426512d849e00ec177914f00d5444607b8240a21b130c2608764a21701ac87790f8a07f1f0c81f50fd8f8a1dfc33487b8a1cf21b443148579082215a481c3431203035c01f831b11d923fe2e185e287df1a4c2dd43e787ce1d741f748fd861e155c05348f5a22213e232cc1f70cb1214e1a0885291db020488548938102224a475c05b21cd23a63b6912c8dbb019436e47d786861f5a3e8c05d0fa1239e0f390fc85db021417648e3810244fa470c1e722cd237e0f3914891bb079c88648d78aea4532467c08122a101be02b806e80d7015c035407180ae01c2036c05700d906ee04181ba8543016c150409b8102026a177c08505dd06f604181bc837f020c0df44f980ba13e204bc081012d13f602e84fc89f7017427d42a580b60a92153c05b054d05b602c816c82cf01640b3416980b205a20b5c05902d5059602c81648133020404c42f1810a0bc245ac8f511cd227e47a88b490e323d4438481b91ea206a446c901113d20a648088288fab23b43ea484191da2102404c8ed10111fe647e87f88f9f23f43e7488b911a222a435c88d10d520be446882e903f223440f48cd919e233245fc8cf117d22de46788b6915b233c456489d919e2272416c8cf105912ee47084ba91ab238446a489b91c2226a3eec9030fb9234e48188d29103220446b48c591022312452c8811149230e46188de908b230c422483791ba20da3e9c8ff0fa520fe47f883e8eaf23ac3ab488f91d21d5a3eec8e30ead12ee44784ba802b1f7400a47d58faa00523e9c7d300291f3e3e78014909b036c02b884ca1c7016c87150f98206016487c51738ef21e62844c08d2111420e0469082a10b02348425073809e41ca83bc08d20ed40f607b903c8a9f023c2a740ab811202aa053c089014d154604785508aa7023c2a942b780c60ada186c08d06190c160468304860f02341834309811a0c22814c08d20510c2e046830a8a1b0194286418180c206020c3c061030d0626030818880fb017c03e40a581120292051c089014502a604480a8830b01840c2418380c2060a810c08b2041072e04581ca8393022c0e441cf8116073a287c0650a1d144603285108a1701942855057898a415a80bc063202d45c63e287a2a2df0d94895485390a60bba8b6c06103f6068c0c0484da28201aa0cdc1fb00c2066c426516b8d6e00ca89dc56d0b6d0d9e3a18366a233037488c51078ef21e5242ad10710a921660f7904710b2089a823c1ef00b60f1489d487d8d1e411a32cc65902da205425684588cb3196443e84588a270194289487f81ee16da256c8c310fd1296256879f0949003e0f9800e9043)) (q (ReplayFast.packedGroup 6 0x1dfc30752ad847612ba955c08f011a46023abc757115a178a747c1b9083d389674c8e8f03aa38924ccc63f133145b6478886520d5439e09790ab874a426e43588fb0f1d424e90b86829c7f0ddc14583389c730e0c09183a49187191491947398e72230c40049cd9c5638e41e28e3e9333023c04586650c71256637b86c0928f170c2f2492f811e022c32089cc9243251c4ac8921025e24ba4acc125024626624a3c91b128e04a44ac4f238ee6426a78cc869115a42fa755c77302be049430090910bc93a6e2e181291d231794713c3a5140b21ac45749eb8112023419d49cd8b9e18ea3f1c089011a0cf2208c0bd004e0604208840d082202f43f1802703124acc539494b8f8e1ef24a1c64d0c3d104620887e313ea009c05e8181031202fc23b894b1286104c4ba494ba55e25d4045894b14aa06e479149438346067c4f544118fc627d401380bd03020624208894313031f0c4afc41322e5250e4eb844d142510463e380bd004e06240c087e314e610448b947e393ea009c05e81890fc6250c4b889cd12be06e44a58a5092bf02f4013818912e2112c05f80b30112023404591ad12be0dfc1228f211e323914783831308f626024afc0bd004e112c0c0895f081a4ad24dcc08f011a26e24e6c7e31286112c4fa808d01121e8419e833b059a4b124c4c08d01121e844c4494392e2009c05e81811286067c0cd92b892f70e2c3b690929297023c04592aa92871f8c4a189f5129625ec3d08027017a06040aa808f0112023420689cd09220ddc4c287270ec20ee44d790e725b6074c0eb8e46939b1e840478089011a0cec4dcd181130b29b4396898492f71e84044808d139a25ec4c4c3770675252e01380bd0302252c4afc7a10f3a067c0cd84a89297009c4f5916d0112022c75549438fc627d44a1894b13712546143833c92971e84044808d139a25ec19d833d06d209b423e888510ca44bc143898892871f8c3d089f502aa0224046838b0eda252c4a883cb10de21c443b8887203211f41b483150676250a4a5c0bd017e11dc4fa802703020624059808f0112257c4a591d3048a27ac0cf92ad01163c8a4f5c089011627167138e90929727ac4a5495f8eda0e2c0aa92d48fc702f40138189259627d40aa92c90fc627144af838b140a112c96b4a05940a3a6c97192dc9d370224046841b1cbe075c7534a0581122814724ceb303ae39da713ce271d36075c7244a0581163cb24a5c9f512be27143b6838b02aa02fc05e808908ee281422690ab0796389c20f887710dd1f8e05e802703124b244fa80bf129611dc3f191ad017a02cc12292e08fc71db41c5815525b2254422687e2a5b3009c0dc92d925b93a467488f029297009c96489f502aa022404592df22da1d444a552e3804e4b668b692b492974b644a552dfa59227d496f92e1929606e496e52df817a009c0c08155081a4b6296ec08901164b4c74952d9a5b2112c96252db8112022c7808e3d03b23a3a96cc38b25af1db43f1c3cb0f1e1f8c47d52d58372424e20f909310f14b4e78381d91c894b2605e802713ea06040aa80bf023a067c0cd92c9089611dc3e392d3028a4b5487392b9128d4b564e6906712f54b4e013801924620542968c6690d312736047808d0e5a2732967c5bb0ae127ae0cd8027017a06040cf8189138a257c4f58a04a59b3cb47a881d51ced4b2e047808b0baa18ea964c0bd004e06040cf92c513e94b1e01b806d227a233a4e6d1811399439e3b6838b074a439c1e552c5811a022c7948fa908363f3a855c76d0716113485552c38b8641ac960c869115a17a295fc7e10bc94af61d2886b11f6407a92ec44524b94aee3d084aea573022404592b79e5239bc0ea8f4ea56b02240458750a5671de43e587989d233a440ec8e3e9c4f074c0ea8e26a563075c72652af8ef21f0c3cc52ab8baa19c431e4eab9e4639a40eb8eaa93d7022495592ad089a27aa956ce6903aa3d224f5d1ad13d6087c7a752ab81163c04791821f089a46b44f550ef8efe1ef23a8ceb11e52075c7374165a1de05923a5c74b0ea217fa954c86506420ea2953c26704d21d92952c05b049a1f3a8d9c4bd23654a8e0819100a543190c92b529f810e15f43fc529d849a09ca94dc141077d4a660758327014d4a5e101842f03914a5607a929383fa033a948c0f5251f07fc06745118b261442946c25b06094a267a98fe91f8a4a240fe92789f733d2c7dc8fcd251707f41ab849108ed4a2624e848d1f7d4a1e3e28694a50301849405285a4ea033c0458438a507481c80f528180ca183293fc5930f7149f6334860ea4f707b408181baa4f30d5c23b5277a27a025a93ac08d06ba033a880c0592201453e8a78c62a4e7094c631527180a600ca937c7c50f7149b63c2876490ab0d041b5885518c549ae1a0824f06220bba884c09b22120db2934c20102220622933c5910a21494e2c59252a4cb080c217835d08ed498e2179084a4c3422c443525f88b60e54219525d86ee12ba92dc287076d496632287a2a4af175431b4153821607220a6c1530036053292ac35f20ed494e262850ca4a31c243ca524f809a15a4926c4bf09d5492e32092498b9e17c2923c38f0871491614983bca487101c1df52418b3e158291fc28f077548f63c38614a4771e1c1f5523988860a3c1df52378f9a1a5291ac75f0d82014c26084eaa467) (q (ReplayFast.packedGroup 6 0x3e5c75a81ab1eea03fc8a387e7101a0bc47f4848d04914c9e2e69188a4c7151c3904ddb922a14742e2859d0b4224ec2f98065034e3ffc7a9800980c2019477781e700c63e5c01186bf1eea00ec8a3824d0fce1fa4406883f11be05ac13b800902060f1418788e71e6a3fa41a492631f6124562e285c780be019470a45c58b3a16849a785170a3229bc3c888f111de23e4454886d119a4d6451a907d0bd6178c341874d0eaa171c2e285c3149a4cec6ed818d122a24ea6edca4500c2017c3388dda922b062c48a81e72202059c40b889709fa10341ff8a0b139e0a7c99353598b3e138c5125357891a091a9a4c1ed2545475606191d48e73018c02f8df500aa38849a4834f0e714d563bf9344a2db45b43c85353818602d40c5824702b54cde433906aa2b710043cd50918026000c8ad47cb8b8242f23bdca61148a170485e9091217d056e030805f266d055e0ad815721e50ff63bd83fd0f954d46032805f1c3a14647fe534f8eea1f0c928534d80ca018428c8eef03223d4a9a5d1470fce0a7c3fc534980ca017c71086cf1c29402e03280611df23fec1e286cf1fda1edc80553479da237bc0c88f3ea68b019403093438b9a18429a0c40f207d4cfe02f8e1ca67b031c05a85bb200d4cee02f8e08a66f3a2c99b8dcf00c2017c99cc18d1ba94cde0308e8b00be379299ac021002e052a745d3350322064c74553359d32063c763533390ca0e92998c45d087a12aa97fc91f225e249297ed2fd25fd4cbe4668684a65b018c030846d072a0fc2995c937125213dc498532980c601841c683eca64f114c1e4532580ca018c991c6a90de122de3b788b721794c8606380b50b754c7e031806108c60f9a98ec129217d4c6e1a188ea8fa31f4415150a9a15211fa98cc75f0ec609aa98bc30d060e0e5498ac44108694c4e1269311869e0a8a986c04301ce01f2985d0590a194c1e2c9850ca55f1ac439451458ad236ae25f854e88b31e043dd435183ee0d4422c416d83da040c0b64a6980b207d44004a4781d2028a51cc4cd0ec927d60f6810303a606348a249f1a40e1e424e9c7690eda1d9c3a687c5148e46b487e866908960d9451c8a691b560f744e98d0713ea27c46448cdb19e21d1439d8475019e34243958ce90b5e1a6c107823916e24c1c56b49d3948e46b43b6846d16be1d9c523876d0ed246b487e8a390cd229a46d583dd08da32e43e2836513a611c44e78ccd0e8a033c64b844b0e9a4abc65585af0d36083c11c8acb260f0494980c47f0bca22ac44352afa1fa1cac9804dab8c8e36ac2369301241b1cac6554dab9a0e33a439d872b1a1129a64a5845d191128e63b48a69178a291c8d690fd06ca1da45348a650eda28e4980847514c236dc3a080cf255e36ac22586690f8a1d3c3a681b9083e21e443d88ab105a22fc3118533261648349838d72a6171da43a686450bc63642534ca47235a1db43b490fd14724c0423a92af08961d3c3a687450e7636b45e381b9083e21e443d88ab105a22fc3118a690c8a178c6ca4a698a6646b487e836514d229b406786690f8a48346ba93078b5e1a6c8f6904aa41b157490681dc984735d43978c229473105c52391ad21fa0d9433487c50ed21db451c8ccd13a6273c3a2872b1956191c98381fd0d314c1e3238477019e4c0e11e85af0d3528e69578a47235a43f41b2844b0cd21da423a8a390c8e3a3c3a293030e5635b2981c647260a4c343a7872d26161e8438784170e5606e4514841f019e21ec41693030d3a03b407c833b067e0a0c18653038c8e4c143229309041e08e40ed8125260d3a3e3958d729473291c87e86690f8a28e42c4869494731d9c52383dd235a1d3c22592af0e9a4c0c5288a390bc6229c4b8911d1d1d4c0e3e28a47235a19a487e836508ea4c0c34a8a47235a43f41b2930d019e19a43e2930f81ee1a62986c72b14494c2e3958bfea6131cac6b453078e562bfa982c72b17394c0e34a85af2502033a957c417148e19a43b3863f0baa4abc92b5301999a1cec66752f98b1e1c6c2668550a55f19a46cfd11f0c1d0f7633490fd235a1f1446192d1255e1a540cd83dd0b9a182c29186e10ec9291e3e287690ed61db43b38cc3148a291c6cf92f91b3219943de87b908e611d43a2873b019e368431f876b0e5635ac2d78694a5f31da43b58d9f0eda330c3a7874d260a112c239847508da4c0432692f919ed4c065238a450f8a1d9c3dc874526054be6980841f25f221ea982c76b0ece1da46cf8a47148a1f143de87bb0cde19b43a393038e76033c6d0872b1ad616bc6d086170e5a304c04f91e720954c060dc8bb0a4bf10f492f52ff923224b4097891ea5fb4bf44a2812912ad4bf6092812313294bee0308183004e033a97cc8bf0c3d4bde21e87a2a5eb1df43dc52f38b9a4bc63c38764a5df1f3483247998ef610043cc52ed8e9a1d3c748494b8f02118c4a552eb8baa18d49298614a5d3173c3478637239e492a973c1fd24e94956355918124aa1c82926c6c100a64932972c7870c154b8e1c9813f07794b8626884e100654b7e204807b035d4b7602680aa8f971f2c3cb52dba5b626e24a8c089011a254296dc089011a0ddc1438338a5b30a1c1df52d58eb21c9a967c125217d4b2608e85e4a58b0d243fc519183ca464295cc4b321e54ad606080b3011e022496752b3847606b2957c5cd0cd2) (ReplayFast.packedGroup 6 0x14647cd8ef91eaa06448b2907e865f008400b869d0c8a069c0a5410584ae1934940806300c2017c19784f52676375408285c70afe1a247018e1b1bb237d407283430bf6243c16a8a691bde43a412682a1078a384494380c3016a22740d39356820b4cec082806526d24dac32680611ff63f14777857706860b547ba84f102ca3d4c33f891311cd13c606180b50d2a1a5c3e681a7047d041699d864d2502018c030857f0a3e146c28c8f9b1df23f1c16a81f50bf603748b28f79121e062c034824d26b24c6c34a84f10f26041227ac32f04ae193428a80c7016a018402a8fb91e0a17147d3851b25464ba47468edd1dfa3ae406e82d50d263b442db8ecb0076155c2b681eb09ea38da974c2571f4e17ec326928114894a8e326928100c6018476a85fb14893e9e12b8f050b8a19340328fa71d6945962bf805503ea17ec487900981ba0d0c3fc91010fce00040354f059f720194782832f00c6017c35f82de9f73017c70485c504ae19349af8fa7a2e23ae63cf937b0d31392e3e687a309321a62197c05f065e3744197935d0a363aec16c8eb09bab01949af86c99d723ad2197c2571c960cbc364933a865f1e7c1b4864d0a2a031c06280c3016a019403180611baa40242dd8699041e128c81b823f064a110419783330316473c8b28ee11f0e3dac7d38e6b1e4a00ec126834901a6442c40983c11f71459603180610afe3b947c58e6f1f523ca40fa85fb0102034c95150098f3e193428a80c7016a40226eac79f0c9a145406380b51baa40269bd91649bab1e7c32692810a2a031c06280b500ca018402f8021002e381c6ea85fb0b761a6481b895b088e11040a892e9239e278c51e81b91bbd392e12b805f2012382499d8515018e02d403285bb1faa4cec326928100c2017c77285fb0d2606c47258930a677019499d8fd5266b14647ed5009a0121b22344c51f0d1140263d18515018e02d43e285ba913b1934940806100be379c70d8dd90cfe17ec51f46c986d20b64344851f27011a26032805f20da387a28fc5190a36402212bc51504ae22749bc93730a3e146412b889d0f8a45c43448fdb26f61a7a344c89d22e2095c44e86890d1e4dec7ee4689a6ce095c030805f0042005c271933503620ecc0a8451f84ae22743e2851f00ca14547ea937926f9147e44e937327061f14032806300c21a243478fd51dde3e5c7a980db0322079c28f8fff0f464e1c7e2834322a63fa43db86ef20021b24530538780ca125c1668f75007601940318f97018a02d403587e9107e0dfc1268899861e09da28fc6f700c20194777889d26e64e0c3478f530322036c0318f971faa166416a851f1eea226401d824d228e21943f4883f05b23f1446e90a1063a09ca9c2c73b23b94e0e0328ffca70301949b482d91f893f267ee900d05b23f229bfc1f322a54dce44e825726e64cec28a93790f8a4df634f87a326f7069c0108017076605229bcc025002e17bc32384eaa6e7017c7048515018e02d49b985b6a6ef11040e4485d907e21729b3c51526cd4dd618d90e089eb0d0c126831b1126026c27a87f510960a8a9b9c89d04ae4cfc01080170d1a0ecc2718150a6e310340a452a386924a8a9b7c3171bf14cb63c0932ca137426c835489d913a29620b2c0c3016a05929b6c8f110ca42829b5c06500c63e5a9b4cffb0a3a3ffa995c8a90bd5095e0328eb526be146c75d935f0a2a095c9908eb98a323ada12bc51526be146412b8eb91d6e018402f868f1d1a3a7c0d581910e024caa9b3c0c7016a16da12bceb91186198475b805f00c2009400b868f1d1a3a7c0d584eb032215b48ea8e291d26075448c425584ae09543ee53658f164d8e3ee88eea6bf017c6e8518580be01848c24ddb8fc21e2a44ec67d0012376c28a80c7016a017c2dd8e1a90031aa436047fb8ebe1d6430846d1913a23e20abc973043e2842082c34300aa1fec400931b0fa643a436886cd020a041c15087dd02ae23bc3c5893ca67b0d348a9507f85b23f1a6edd07f1bb6002428a80c7016a018c99e85bb1f360b547bc803b049a0b647e380dd06864d6403590ed0fce402c87a82a2a6b3018477c80c3016a062c0c882411ea941fe0048515018e02d4032907f0b763fea9a8c40902a141fe28d80090a2a031c05a85bb20111bce43283a88ddf1bcc3ac86ee9bb7002428a80c7016a376a782cfd50a363f7a725cee503223d3a6edc5bb1fb5245683f87908b8b1454990400980ca17147ea89150b42171400493511bb539067208f0503ae392a720c1d903a639029a8c18b26b1376e0048ddb122a14742e2934f018e030c032806126a23bbc75a867b031e492c49e8931125a1e9e3c8877b8fc241f2004c0c3016a00240b2c1a70481002648a851d0b8a16742cf85a1269e01949af818b1ffe3d4c512877b02ca00223bdcddb122a4d442cf85c500ca14747ff8a25023a031c061867b0c86019403187a30d76138c3d387ab146a1bd43bd416580ca018477783b3023a059445988f10f2226c49b083a510d222b483e84e314754d863aa874f0bfd05960f3818b023a2194454907d26c20ea41d2914707060e240b2536189c626529afc915269a24ea6edc9151bb6062c9a680c3016a09029aec0651d694d6e0c88e8c9bb724542e285a11bb624ec9acc51d00ca3ffc35f9358a39315bc8e4535980ca018c030805f1dde)))) (q (q (ReplayFast.packedGroup 6 0x15fc2fd832b102e23144ad865b0c2e072c6f181d70c36372470c85650149172e02f8105031a379c0c580c3016a172c12046a78eb61d8c1f845cb8a2a041414d805f031a379c19785cb094212643d145cb80be04140c5818d1bce030c05a823e8537041402f829b0b8e063c70445c780c23b9214dc05f053638221e3c0c7016a44ea14dc29b01a6145406380b5267616dc2b68e6e8537041401c806b26760a6c0308ee500be04e4082811d0a2a01840d793210d1e4a047ee85fb12610a6e3f3880d0fd2041401c8139023a1454031806100be01540d48905078e3d3c7728f8b113a23840f380ff1fae15ec259829a878f017c082811d00c206a448287e7101a1fa409c85190072018c02a8f4d1dc63e2447081e701fe059c27784f305370a6c3e9432b83ea17ec0b3429b85361fe209cc0651faa04e42e3806506560f1c7e244bb8fd201aa1e3c139020a171c01c80650b96063c25d83c726d644643f4883f05aa3dd4126831d04ed0f1e03280b5002e0f1c05244bb8b96047428a80650f264da444e818f01ba030c032806300aa3e5c25d8ff50686446424687e7233e1a9c7fe489d804a005c2b1902d1043492c27547938b96063c01c806526d644643f4883f05aa3dd473e824d063609da353c1f5253d172e03280611ddd14e618d824d0686240429c84790fea2104425929d05420e841e084148a730c6c04b44bb81ba019403180611dde3e5c7f4834326fd0fbe16686c086570b6424e832b06d2083c0328515018a030c05a936907de08fc0c5903708820ffc25d43ef818e02d41f744bb80ca018c0308eef1cfa4a247cb842981a60842195c06506560b641e3c56d26d10cae05a8017014904e609c80651ea508460f9933c82730194030907f027208440f38eee842301947fd85c7020a064c06d80390f26002633e8008827341fc2e381050326036c06180b500ca018c0308021002e07640e981391f2a3bb473d8f3303ce028c0e4830f082e084419883271ee63ebc8a3824d0692453a108c0210186072420b806100ca3bb40318f951f86258488c91530fce3f9c892929724e63eba09cc10503b2171c0c980db00ca02d4031806100aa005c28e889d02723b847698e331de602940518569061e0b647758edb12c2021c2b991190fce1fbc3fc886104220daa09cc021018604142e3851d113a07240ec842900ca02d4031801702723e1c72a8f99014a028c16c85691f023e4c0438573078e0cac2178f5f1f1e0d1447343c785b20b5419b413983ce041407f80210b8e147444e81d303b2064c06d803900ca01544108e6b1cfe0b647318961223223748a987e70fd20f1c1e18e75101a4a5c46f8e5d010a04e47dc87f90b9614e435384ba91d3190c2b84821a0fe171c08280b5002e029405188e906620c9c99d851d00ca281c2b482d913d23ddc7d980871041281e2b9856913d3019416c8ff891d323a44d0c0b5002e15a405248e992c2030c01081e70392064c06d8065134223a42b98ff4934302140438fad085e454c7f2496180ca00841a1834d06923efc94b8fa291d3079c0c980db0072015487d489d83a6064c06d8065016a018c0308055002e39047888f251d863cdc05281e70ad23cc416c80870ae63c7c88c834321b910a683f879f0f421a7c21448218692239a214d07f0b8e04140c980db00720314061806500c63f4c214889d012207644b09193123200247ca8f33081a0ffc035910b0fce0f144108fe722fa49ea44ed07f1fa610a42e381050326036c01c80c501860194031806100aa01ac3f387ed101a208441b9149113a3e547768f3311c2074c93d913f208e0f0420b847908ee3f9a44ec5c7020a064c06d803900d61f9c410806500c214740048935081a10241ff8413140e26844e38a5d0706227476192d703ca04040e9844d037522760c980db007201ac3f3880d016a0194031801701fe079c44e81d301463c4422082f111d227a28a4d07f1fa610a42e381050326036c03289611c8239ec0f38009045110a62e381050326036c0328063229225840f384291cf6395428e80091cfe24d416c8e6311ba0f0420692a30686454c73a52a3818a030c21384769fa741fc2e3810503260474032806100be3f4c0d48009126910a608281d9229225840f385c70326036c01c80c300ca018c010919300123e540e48429084e3ebc7f3834922a5464e0f3918f81b622724b0c10500ca01847768e33001225828a4c0c3016a008400b9377014525860ec8960a0ff145406380b500ca018483f81e703ca07ac7618ef123aa19942dd507f8a2a031c05a85bb0b8e04140c980db007241fc874d149106941fe33e85c7020a064c06d8229020a41fc0ec80651cf941fe05a80170ada0292004c67f00110cae05a80170656028a7dcc08504a61f4a7d3c78707e13c169408a489d7300f40eb81349d5b030c010842703910cbe0128017065d37560ec91928da31e2c368852092270f1446e489d83221e4e8c7806a8d2f0c6c04d449f893e46ba2dac2eb203113d6457886b075113c66e78ead0a323aba0b2c7630eba1852082c1050a2a009400b8165065f191c32284ea84af1f842f1416582ca041428a80c7016a15ac2da4165820a095c32680650042005c99d8dd5065e059427885c71ff63d4c9a6867f126a17bc9a844f18c9a0cbc0b286890c9a4a040318061113a) (ReplayFast.packedGroup 6 0x435e8fa90a3225d42de09790bea1230ddc19f5089825e41fa841c7010d8141fe3b590d6a0eb4db480f506d915e21ac850505d979204bc6cb504783f2033a821c129025e2a2281bc009132540a614586c0a01b23c43c5500b85160cfa27ac12f09e9401e004895289eb13d42f54a1580122852802c21f03b53fe61118a7684c309841ad830c9fcf1efc3de877d1ba93f96097821f1d3d3f8e3ba87bc9fb3087c6a34fd383f209127e4c289067d3f0e1bc833e9f7f42dc2f24fb981ca43827d9c20923a123b606b88ec90a7021442948e181aa23827d7c5d524393eb6072836e8d8f16043634fa3840a475a75cc1fb2085204e1a68812938f1dac4e3410182023ae234bc03f0d2d3e6601d929c86af0d5c94a4eab8b823aaa7cac7c525a13e4e01e91de9f1f064c89f42ed86960bb2471c03711c50bc607582f087bb1dfc1ee4f8981da02927c0c11121fd3dee0ff919e9eef101491c48cf81a6233a7b9c43d20e939fe3e38e7e9cf70e3c73d4f5f8f8645da4a8c44712a11cde10287369e6f1c748444f3386b640a277ac4bf0aa13bce36787d09ddb020c04291f49dc716541af80ce9dc31d742194edb841e0ddc25547e18fc2408a769c8b90c451e6e1ca83e88e071c0c3cd4ead88ba1eea73fc46308b139ee21f84329ceb1dfc8ce4e5d8ec21bc272ac3a30eaa178a724c76307d939061c7843f086938660c39195036537562c7835f0e3e1d223e8d0910fa129763bf85d50ce2182a52bc67124ad28fe3e287bc940f013c0a849e99fb23f8c38a8faa938f170430149a59c923cb23c9c79325623c1a4d0c6450be1147e28f906c92c3387c28fc51f26d11b0e01b86c2926b09341a682a0922b039c8ed490f808a04240ce814a9213173c31b489d840a054a426c765221a1ad40194817897a461a3fcc6db260d14be079852f00f91ce613090828d87034c93b806a8d1b471c23b45658d6e151439043c785fa0cda197c24d054209e441f884885e30c9c14dc04d014507c6041810303da43ca09cc0470a5a01f2090c24125de08fa082c6cf2621002603085150272002417885191df24c840308063001204e4082829b05e23b5428a805f0a323be428d8efd05b23b741e38e3701a600e408e832f02423bec34787c50d1a06ac76582d503b2064c4268ed10e72205c774853908024a8a090c51500c20bc402f85191df20f1c71b811d024206ac76581d903262462090c515065e193472580c3016a08fc030806305e23b5428d8efd05aa3b44126864d2502145428c8ef905b23b741a183c71c6e034c08e889d1dea12cc2bd8087007201540c591190fce1fe409081f12496475476242f180c2017c6ec42a38fea210413b412180aa43d415186c309ee159448787cf08120484178465b8cb623e2473c5bf0bc5238601e8dd491bf185c33d43ef85b20fba344c1e701c244022fec7910b8b170c12b4565945613dc51742f1933613dc4d242a78bbe1d92004c10501fe0a6c09c8063001214640c782a70d123e6c16c8fc701ba44641a187e7101a43d416a8f7921da0934151832b2016401a153c2f1020a00240c7813901fe0474030805f0b8a06ac2fe8565054e19a449842a7827213cc27b82f1020a03fc004818f00be047403085c5035617f42b289050a2a146c14d806300aa0f1c34688df1c9a3d647a180d305b23d1c88c83430fce43d43fc8163054d237e02f811d00c206ac0c7881723aa492c46f8925087e4bf246fc0c30042105c0e4481780be047403081ab12321e4e0ec81d31c891ce602f811d00c206ac061802124624bdc0e4892512324bf4925893303724b4a2b2c515020a047444e83c70ac917f632685fb250224c22e2c105023a0bc4347867d0a2a04e4004818f01fe22741e3856503ea15fc2fd832b102e231432e45658272146c08280390536018c8068f9d1d0a40147e48081096644643f392a505aa3dea178c1050012063c09c829b0bfa0bc432685fb2502159449842f1827217f439c8009020a063c28c80ff05360474031806100be4d3c49e81ab041e1a14468888b0b8a1a247cd840d14220b647e391190fce2034178847e8e734d3c52e45fd8a2a031c05a85bb020a00240c781390a36146414d806500c21a242fe860d0c9a245449a80631f360ffc38089c72016295a2fec13900121464344851b0e7213dc2fd85fd0f1623e446686810e02295a39cc1050012063c09c851b0a320474030805f147e24c43c881ab11f2083c32dc8cd0d0d172e23f857588961ef22b2c413149100262e5805f020a047403085650356379c28a8009078e37240ec89188013017c082811d00c206ac6f385151c36002449a832f0f8a1a7a2b2c5cb053604e4082805f0aca1a2470d85750f261ce446f88e103e6196c70848e181fe017c02a905d0102021c6e489a11c31196e28a805f0cb60cbc0f68de31d5a45c239cc51500be04e42b28e1b0cb60cbc2ba80631bea031406180b5078a38443e286950f6e475c6f1808311c207b439c8e0291c304e42b2829b05b21a2239cc0e50e71196e14d81390aca041407f85cb00be386c2ba865b04911e4e031805f1bea0d0c3c948df80be03943c9c2d91c05196e031805f1bea015424e848d1c0638441a180e5078a07cc82e890507f624222b2c5cb0272041428a80c7016a16ec07f80c3016a017c01080170cfa1a3c9408e1d03ea)) (q (ReplayFast.packedGroup 6 0xc447d44c7f987e0bac63f548f8f0e2582a46c6c10ec20edaa45c391072600caa41c3972905522610481b0a90f032c2864bd99e5251d47d48bd91f9d52160b881aaa9070e64019500980b64022a40c22328ff167c343547da5c60ef41c88032a8f71e1c2ec83990ec9433e3c390cea8f305e41f346c39c121b0c73754778ec60fa2a3acfcf1f7a11ec7a754738f6e08241f3417f82fe48f2a38c10d021e1d92a37c39907d1321e1c28383190d51b60898610a8d7177431b54698d9a1f72a33c7b30ec9519617e94638d561c9c391858f1b552bde3958af6a8c3176c2a8545f8b2214c229ec53d209541562b8853da3ce14f482a545d8c22469c305545b84da0b7aa2cc4bd0a1d36662e185c11b31515e3e69230a8ab057c772545388964a0a698c5c30b8234c2a28c45d235913263e284c8a89f0d7c3df544d8b8617246c053d988de4f64219544b8b5e16a4067484d8f062132a07c787281d512608e90bea88f19dc3dc53a58eda4e92a22c8b111dd510e1118de7031e3b2aa0fd41f10c54e1e2e493870c3d4ee61d293b90c0151061c18129074949868579261074950fe4328818a87b19cc29f8638a70f4e1c300543b8cee140c30654398b1a19eaa1bc11d0bd550d63278682913f1724327889f222950ce1af83069c4f04a471353f380624fcaa18c3831d351c1e3838f5ea85f1bdc2fe52c98b864b241de542b819a0d7ca15542d8b2a19eaa15c7c71cea19ec3df5429822a0612a13c77d0f7550962eb931aa847002450e54218bae1d92a0fc8b90c3d50761118682a837167c68954198b3e3542a0bc5c90c9e421a3cbc4130f2d4db61c0936ca72304a49c8508f88ba423aa0ac58d0aa1504e2cc864d0d0150460948946a81f0ffc867540d8c3e502e32687bca813088c24154078efe4f52a02c64d0c39500e3b690d5a1aa23fa7d3c1791f4d500600e803109d549b602382e097f71aa49364beb97f62faa9ffcd950e5a30329fec76d0ed232d29fdc3830eda0f229fccda90b86363a9fbc00912514fd602f81b0a7e700b42ef93d0a7e34f7c219400f9dca3e2c7048fbd1d623f3c1a683c5031e037400753ef881a06c290fd1150c9e487a9f6c5c9210d4fae25482cd09554fa621a8437011a4f7a9f3c08b011a10da9f2c59520894f8e2e6931aa7c302ec33d4f519ea23fb433f8feea7bf0e6c1ce8032a7bb1abc1354c938eda1dac649508f886e10d4046875d211d4d9e9b393d4a7b71174254508f8f8e1174847843727b30d7c3dd53d788663cdc3b253d58f8e11743de53d38ec61d6c23683eaa7a30e6c3578764a79f138c611cc230e561cb45ff53cd8b3e357a9e5cdad0e5a305a612cdbb0e5a309a600cc0118494f263968bd4a78f1e1415886a90e021bb29c5c78527152fee396872b17f54f1637886ed0b26142a9e1c11d21554f061ca846d08694efe1ca846d08654ef64428482a77700cc1cd884ca7732194459489f917a227c84353b7897e154a9d0c5ff270f227c45e47c38f864e1a7f3c43d1fce1f1c9d050c3a1860ea26b7c21f0d052fae6b7872f18351ad63c286b50ec92fa621c843506ba0c1a5f3cbeb17d240545f34b4d843e2d329dac76108654ece856878ea7631abc14086c0a75f1e0c3b250b3905a42ca9d6c78510991f7e3ef878ca7570e5421d53a98b86366e2e08d9aa74f04a42f253a58706239486053a38252464a9d0c45d1dc14e7e71385ea8da713dc37c86d2a73b071423886370eb61ef2369c6d30f1d234e46988ee8da723dc46a86d2a7370e0c3b887dc985f1da461752198d82139c90c506da0da42fa473c8e70ec94e663198764a72f032411f5395825229fa9a6d34d203d44c61c191310f1d4e4e04881e0a723389c98e538f82be22bc40f8194a71b087c10c8aaea7170ac48ac5389972a1cac5d353878eea1ee2025c04b01554e0e11d8698a7030e0c1d14a39899628e2600c72b0e5a30029bfc58f019d4df621e839508b610d26bbc75b0c6d3096612872f1aed4dee0979192a6f3012c052537786d20cda9b9c5830d29464e9769192a6db09b41d1536b922a0cfa9b4c5dd038e18da9b3c75d1ee54d962c18550a6bf024419f535d88da1e043de5359898a162c2a8535785160cda770cee10f794d4683484330406072a9a6c38322614cee265811920b21552990d099217d4c6e3bf8764a6231e0c37a5091888a4242379c6f30f1d430e8618790a5d31bcc3c552d3843e2a322dec6830b7a1e2a8b1c08f0be212fc8b152d187f20f9a958d1cf0d314a8e10f929f889a4a0a7f1c7c31fc528860048a20a53b06e48fa521f9176487a94ac44b07914a262eb8032a287450c3c75137825244da93dc1790c19477e23691dea4ef22a42f152738f8e1ee291cc6a30ed24d928efc7810f81476e851918aa38f163c1af91c6a3af1e041f451d58efa1bd28e8c26904b61b028e3c30d006215528a7c6a9229d467e1f5919d840204440e551938f1e461e478886511523efa8bec7550bc945de80a9097217d454e07b85baa29f1c04375514990ce42827f3c45d1fcd451e10f81e0a0170ddc80546f38de623c288cc12f223144fe019839d12c317643b2451f8a3e258289dc12f025229f288cc21f221742849308482969b120c5a6878ca113170484448c79172231a880c125226d41fe2e0907ea1ff43542f550dd9c3206c27f3c7c71fcd) (q (ReplayFast.packedGroup 6 0xe148c588e50a661c5c1748729139501ce00488b110da22ec43b886500aa0e0c1e483cb00e629044f685c9202a4454835912f231617fc12a84b30af601041a481f080e70a740c881e71176219403987e70fda203441b82272142074c88a94a4853b019402f8e170d9e388a012c47900be28f44e189e5070641ac30183cb1f1e057c14e8e0a8047008c062859b060a1f1c3df87670efa1e043c788f9119a23bc45888f110ca031c341820f095210343a4802513c624944da93ed13c900963ac80c7004a41ac3d187270a9e192497e459b8f8e1d9c3c788f9119a166a2fac06300be37dc78a806d03a645022cdcedb0d05084e061802126ce084c0e5429d881a24ca109c7c70f0201c44d58a592a5e1dfc3b386170f9e1904321878f11e223e44328877115223342fb821320fa2704083895a84271a0c4ab82130d021a0c0718017016a0294031805f053a255c4df8a2321a242840ec859b269a39649a58dca80e326ac52c952f0efe17d452287670efa1e3c47888a90c9e1f1c3268071149654ac83e8a2e8bef1e043be89c90f9e19044b28a2f020f04bc85040718ece1e043c788f110ee21942fb85fb0c9e1f743e3864d020e0a74485890d2a5626fc4ef838302c241ac897804100e124360048a1909ba28b2485c0c300424d9c0e588650f021d9c3e78641137e255c1c18161214204ac03847cf8f8e4bda14ec911121a3bb432092f71215041e45490bf020e04bc4a4890702621d9c1c180718012062c032805f00aa10347c38e07053a01c447287e70d4a1f3a083c10701fe1792a9ec00909ba285a3eec7810ece1e3c478886511521f74a9d953d1246252485b94f0aa7b057c00489292142137497e553b938224c44ad9469870653c23eec7810ece1d74061802103963dcc3ee838528d224c4a9cd4f112b551a632789c3238b193c0af89328fbb278c32789e48c070e1420f45f58efe29143c0877d0c9a26ac52c952f0ece193c32a85f51392292c1c1902325ae23bc43683cd0c061704a9c8a2e8c070d3445880090c0609543ee84b7238917d652c864f2a5e26ac3b385f50f1e23bc43688b10c0651a41c183cd0d9a4e92a34c7670f021e3c47788b10c0623c4454806300c2270c85b8ed50ece51a285bc7c70f020e144da843d12921e8c32090b7137d17d603280610bea3bbaa9cc7c72a571d6ca955537949228ec0308021002e24f40a7815f02523a32a9ac0db044e448e891806caa67299c03180611daa1b2c3858efcaa6310340d4552f8eea29baa96c0c7016a019402f84d90b7214c2a95c6410c6e54a6061802125ee0722856d0ad2199549e09785eaaa4b193494055238efe019403095218baa5482992c787264954863388614a64b0fd49944f8d8efa4c927c3c06500c63e1c2fd8f8caa3f018c02f8409051e0b8aa8ec06300c21d843ac83ec9be737cc3678e06aa3719043d152bfa57e1e2aa8cc38b089a0f22a8bc0a5067d5306032806300c21e14a60876107e147de22091f68fb309343ec8934a01711148054fad868e3eb29dec18d27794f6e3e393da9fe719347f9543d8c8650f28e3c71f238d0f1e22083c68d2f035c34b4f9381aa3e4a745c63f1d1552b621f94ac87bb19141ee453981a614e29a5c05b2695196602c865886530ca483b94af2a2b0d7c91148f58d9e23d408253bd83ce5292954c31f25524ef21b9c37b06e6033aa89c6450d3d539e3e2863f29cd389e98e83851c4d5446028907b0295543e1458800aa1b011403e525b888e496aa85c77d0e8e1eeaa84c7c5235a43f47ca846708ca16243d080cf01f212baa83d3b125c15416097906aaa07111c3d1550180a213aaa7fc76b218153f6337869aa9f707f41b28695225703dc89554f9a19653de846906aa7b31eec1af93d9086e045c0e554f5847a53a2903d2070f1953ce1c294f1824642aaa77c53f0c6953b63e29258a9d7170c09285e52132432a948c359252153a62338465019d539e332869aa7b710f49ed54e580f605e40d754e39b761cac6bc54e19d6238240c78ee4a3c33cfc7518e5123c23b4299ec7231e661bd2481cfbd1ede39bc4818f8a9e27378c7968f13267a3b12a6fc08b011e18eaa6ec17d29b71844a4f860ea9b305f41f654d787d60aec1f8548fa906523aa6ac17107d9534e3ad875d0235534635494cf8f0a0ac49e254cd81ce029aa65c6c10d5a13aaa64c3e705721b04a63c7610eb20faaa62c6af0502530e155826aa9831e1437854bf8d5e0a0c36054bda3a20c32a10c051029d4ce63c39420a0ab415434a4e8b8cc2495a6e7ce8b1bca4ce46e750eba1d604d2a5dc31108f9347e397872d1a3d25863c18960a973022c0468438a94f3ea47de83131cdd3e9604794a69ecb3d947d28e67062e3da2a5bc44d083d3d967b283110636397a7b2ce5106263d92978c5d525e152d61a983590e4552ce1a98304a9633dbc737831b1f7908061008182a95f096c18554ad871e0ee2a55c20102220602a54c20303a1529e25f8032a6b7528c74f935b1ba1529607f8166a947528c6ec81931d95528e0c6818f1bcd3fce2be8ff298ff31fc5e844cb8996153a433c8670745186643b88e50c32107aa50d253282a182aa4fc5910a194d262fd9348a93b082408d549b82e606aa6cdd44d1b36361aa4cc78529061d92a4bc4bd291552561f69493822a1d92a48cfbd1ede) (ReplayFast.packedGroup 6 0x91c030805f26b5128622594c11481094602a80090e0e285a109c1911da101569a7821304a20e0c3b9800900aa288449494f112a5015652c82130046019402f84b902be24f481188f9119a1a0402a870b094214c4a0993d48d032964109815f0782030c05a8247082a249c7a7821f123118067c583c51f9d12e610983c1001202d4031806100be005c6ec8ed51dca105423c84b905aa0b647688edd00760d0c06e806f0fde21841b5830f0636028c71b44b984260f040308ee5082a1f1c0318ed500be37640328eef04a20e0c0118a591dfa12e43de8efb0896122c32b8edd25ae245c3eb44b980ca017c298859904260f040308ee5082a11e46ec825107061dcc0048a590042005c326952d029e54dc74692d7097224b49d98131025e07a4a9a44b9a6b6408c107932f11f1094610987730782008c0309037123e057c77287071362105481188ef10da22c4300864d210e170426e899482c33c648354055842605840b187c714b2408c47c88cd11de22c443688f1117621dc432891f070624143b98023018e030c02a867b238a24cc3de93d50b924054225892525fe1a0434188e50bfe15ec25c93fb23161a1412880e30692010487946018f8e1ef49ea844b13160e2c1e5459b8896502a109ca59018e030c05a82130c9a19ec9a7859b048e1804491932d09411806030805f0042005ca51935b029e1804996870d09ba40da386c70d142227e4111906b217221a2386d0230d0a23e4466941d13b1180620a89b704463d3a2cdc2130c9a4d3c52c82251246275481188f9119a43444a444a1923e24f42508924844b0fe498f4213844a084c2cd45f98e1a456a109ca59018602d43008213130e252c4c78247044617e2300c0230c024f544a589b48c03030c05a806100be008400b824702924d6a2fcc06500c21c5a109ca590426008c06180b500ca018402f85f90c02091ca5186851422088c38bcecb0bf63d4a342c76b21351806030805f0f8e252c3de89d5091a1daca51909a8bf33f8c22585f9081e10044db45f9870a296406180b500c2017c23c9261048e510a2cdca59044a193c004891f124624a4499932d124a1284383893c89431dac811909b11e20474454924b20fa24b2112ca59018602d49a784a1127a247c491902312964cb447888fb048e249c492886511160894897806300c24cfc7ce8efb1eae2374876844f08f9128601180c3016a01847ee933f1df606447ab8247094212343de42558d6247ea0add0a102af42340ed40238046056c2cd934f1362180412a934f0ece1df4533878113aa0e0c9a78a5900c601840ab82491d961a0c7a185f91fee232212ac15b269e008c12a42278b8217fc11388b28c03056c9a7877f1491166e0ad864d0b361dd4782459b8eea056c510877d0b3617eca99459b8046056c12aca5900ca055c1248f52842701940308fd50bf63b920adc0230426263c0ad864d0ece09549408a010f0226dc3c788f111520e0c855811d20fa492c4ff42558c9a296403280611406193c3068a008427056c52c87670f1e23c445495250426193ca9e88ff1455084e2cd815b14b226ac30082130f021d9c011806100be09544e142139266193c10946018f021d9c52c89ab0f1e23ec44587890046018c02f818b0446120c1b4841526a60474a2d86f28b3726ac0ad859b0c821d9c3c788f1115218049bd8a348c031934032806112ae183483e895a8b37166c52c8223043e246452c89ab0ece166c10f8601070642ac08e91848c031e044a445f780ca018430689c08b37166c0ad45f584da0b822cdc76714b21e3c47d888b090623e4466868701ca015423f834503ee15dc3ad864d11e220a42cd8637036a0024450896d0abe47ba2cdd1f1120d056e3c0815a853b0ffc1f3422591f6222c47c88cd044a1a14072848282b729643b3878f11f2233414e8d6f128a29643b3829d0046056c3c788f9119a35bc030805f049225240d5838327850a760ad80230ece018402f898f136e09561c18249218e42aa113c8a920f9084e3bf893082b71e043b38a5900461e3c47c88cd016a030c123815b124e35bc48c415b8f12105401080170292056a039c581049a23d2038c71f0aa1009643b8602804701c44d5952f0efe296406380c30f8e008c33d87b5004a1d9c3c0878f11f2233447888650eb602d400b821323d6190c2a390670146089c341807313961cb44bb407380e64282113c9690e5a2502109c78f11f2233405a8017014a1a0c4e78383215601cc4b640258c5254a2011d52f14b226ac3bf80710426008c3b3878f11f223343ad80c30042072431b86410d06083c3b387810f1e23c44548025138242dc4a490e7137d00961c18021002e0544030805f215654c497e40238ece1e043c788f1117602d400b8023088a028c01289c1138626d44a481f183724452012c0090ece1e3c47c88cd0d061a0407180c30042074447788b108f20e0c9a690ab0082009422581e900e625744ad85c90c02421c1e285f480e7018c03081d303b22732012c3830ece1df43c0878f11de21b41e590ab269a0024061802103a223e446688f110ee219423c805f004a44d434080e300e61ecc73c8e131e5e075c19088e280471d9c3be87810f1e23e446688ef10da23c443b886508f2008c22587b30d021a0c071802500e622ec43b87670eb227044da85c9202a))))) (q (q (q (ReplayFast.packedGroup 6 0x52441b802d03ca08ac41c88610a460dac19448179dba06447014523860a545418543299bfa00dc8c78ed8845f00dc8c78ee48133083c06a8347000213cc0cf84790cfa08bc41a88330fe63b0426e85230c8a1f3434f86990b0e20c43f592f7113a026408e923125de0ca49f78a7b14ea29dc1c283a72302218c546911d05d647d48c88dfc8653191497787cd24621e8c10780d5068e0004279819f08f219f4117883510661fcc76084dd0a461a7c34c858710621fac97b889d0132205c0288dd3090a103479980d514ea0ca418f88589ba706c42528149005a4212427c02d0291205e322849f03622a3a04cd2f7007e02642ab8ef5007e025c187884f01023b746e98de11bba38046ff8f33020612cc9528df08a47148c06a800108f219f4117803721d1148e1078001033e0d1c29193ef1235148e32287cd041e13cc34c869f09ba205c330866b0be6148c25e858720c2019423c867d0002035411788351022067c2f683471d8637646f181e702cf040c0b34ec380a2042c9dd81d09d8319143e6820f0d321a7c332902c90b33b3c7b38f0910b23d726e9c03f00d5104617f8722833f19143e6820f09e61a64000834708220424028819f234e0fcc0a444118f9a191434f86990412042403080511ba612a42528443029210441ac897122c1104625284a9087a08240308ec102f210441ba91609d83116486e4dd38c8a042402889ed0886374c0a44de1807e213c9b780969ba71f3434c82091f2a118c86e4ca1a54e0c12279c347041e1f343228e5909e61a644f2cde126b52026101842f22d513ce06a8347000227942f0867d08f23284760820f1cb21f34117883510120404322869909e637846e94ec18cfa11e406a89e5007a00040c990e9045d39e62c68daa9c27191434c49e5841e1f3427983471ba211e406a80010cfa27947494de19186191410485f10ba6060a4f2c1e5045620cc3f98037237500063e6864525ee00021b5c31306820daa000c6450f9a0004107869913da12144f249ed8c8a1f343d148379bc6064476247ff890e1e8a000c20f0f9a191400084a9087a279434c44f38c8a1a6439b85f0800319143e6820f0d3207640ea8645000239e42f840018f9a083c32291af095610f444e87cd041e191470989ed0a2a0d1c0ea8587235e12ac22180511d9611e433e84d7000213cc6f088370d821ffc3548522906f1af4a3882bb106d37862219370906f41846f08ec31e3e3cac4898f1089e719f423c80d5068e07544f68e130c8a1f3428a8587235e083c25584430002378c79a8f2d23961f5c0f48ec503223c4a116c1e91d81000602880d509da1ffc0a4818b033e3b1427981e7000208b441a87eb00d6378a3ffc0fd021213ce76284f30322378a279c0d501023b1402c81e7045a20d441b87eb1022059c77d84f31e5a3c841a287fe9df746846f04ef581f216da3e8c6cb0fa13b2e08491a893db1f343228347041e3b2c34c92f7113a48c423c867d1df622740ea8091041e11e44f6819f1de901b601b806c9df701440ea814902123bd606a8de31d8a00dc0f38191224608b2765cecb13413b6e05b80cb0b6d3b2e10781d903aa1f3432286991cf31cdc7494e5991861f3432281b30d3206ac2f883fb0412388e08a81889c2f160c77a4e13841e1f34a894e0b8716107a703cbcf20d62f826fbc2050391372e1048186995b02546564c9b80a6135c0194347841e1f343228c9b01e61a7a058c34701612156127831110a9328607f8ca0993b00c40178c9c9943079c0c681d9007a43ac1164c9d873e443264dc6450f9a083c34f86990a56138c5bcc5870b6d2b7e817869e8b172eec545822316fd0cc6198832704d5080608882008027061c0c280b7003601f2006c58b098a144a005c00b09f2003400988ea94cf299c111821f1509299e56f821b16f1292e31d8637097e5052520c6a921050f3602c805b079928f698682de945f1c4442b4a2d8a8e47aa515c63f0cca18da511c19f142304240c24a03840e061a500c129266527fe33193730c6927b67378f4f13cb07640ea8eb1113a3ca24efd08d219527363208a56939708ec33495090d3927260bc81b0938705141df47e18fc241f24dbc5d912ef51b43b249698f92441a4b2c6f71ebd2576205828f12ba0edc3cf91b90d8125763b086c0898710242614957a91600cc09d83b8929310fc1de4941823a2682494c1250bd5249e0b986108d671acc28486f089870a3c9d886c10776130c028813b0065245e2c6854e92231d8c3ae860e921b0da4172490b88c21292471c44311c524263559082920f176430848f587e642ea471c3f3236d1fb60298fa481ef07e404580f722051f7664d8c9f193a45dc65047d78dbe46ca394c0f300be082c8af471781de1a7a134c309060a09a43904495892a12243d1470d8e1647e2340c70b0d5640a22fac6ab0e4512e61fd931e804b009444244a18c822422245c20f09220946a05868280ab015412880090e16285a128c25100aa24c4030805f09725382128c05512620944524899b0046018c03084a1091617d41f894c1070229043b495388beb01541288a49133627043b6953a891729244cd806300be122c23189c10eda17d489844b98042005c0a444a194b2015449882511492266c5008415265a278c1c284b9023a426c9308769094112e649880b50186) (ReplayFast.packedGroup 6 0x91405c8476aa6702cc05e8244a513043c94450d3846e434aa98c3ff055a117ca3c535188820bf48409350aa5f086ca3f552d888e0a4ca3e552b8216072a024c049014950fe0918195287e4282a94c4c70a1d4eb63d093ac918f1a0c463861caa4b1c9c19e858f22891596018830506160d7c2b2551585fa110419e5513906e45c2088c45b26fa04441fc83eaaa1f113410c8f1aaa1b111ca4583bca487110c92148f58886238c02788f487ef0e341fb8141077537762e6923310b2050c09e85091bb95426174841caa0708644f854ff8f22065440e88f88cd71e7c3d0866aa9cb0e341fb90cea48b111c92254cd888e0a1c41154c186720cfc3d08441238e15c2899c443071a238c1f99133094d52e68f38570a94b118c8d654a393a6369aa49c02f003e0522a47c12502522d22a3bd477024a04a45a754779752048c632546da8b62e840918c5ca8b704940948b46a6ff023c031836326fd4a3e047858d251d510e5e48123190150e621e84a8a83b1e842545413840a50e29f6c75b0ec60faa9e1c2c50949216e42d836ca07703e481d409981323d3a9ddc12f219343242f553ad89ae13a42f7947ca733190ca8153778a9a1c829b9c30325c128061c18a0129fd4dc617e8726a6df151c393535381da028a9a5c7610eb20fa299fc28b14814a4e1b292928fb303fc1e287d8a65f110c47a531f8a824772987c569015125261c78948a5ff12f428552c7861e0db28dbd2b925de16ea422c519236d1fbe126803b236e09dc42287eea17712f485d52b98b6e191c2dd42a1878a0a82957c71b0aab15542a886430c6d4a963d88764a5230c3498a83068dd31b8c37487648e734c5439c843a8e3b1ecc38e8764a4e31ee43ac8720a48f1f1434c522da54e0c32289c5930a25481e1038188a3e7018c1ef8765221a045480e85dea3970d8c2c9874890bb217413b51c58226524a8ddd10d24e146e61048182a36f037c037431186220db28d9c0e5069e14641b54e178ac6385a8d7d22d0c0523f607285790b4a23f41b650bb8a4a1fe2834c3b72176013c0a54ecf8b9a183a712c19f1c4938c622090689c5b38b418b83111c6138b671683131d9d2f666978b85025e313a549d483247529d653a8a93166a04a45954a93824604945e54a75953629d40978a929463067c74c49a79eca2f62421c96b146204bc4d3480b9016210a8d4c0d3258d469e028815091430d2c4505069a0d2080c21951a184661a728c8c2330d312d2e5458ba502522d2a8c7c2050c5207328c2c117039145de079950c913b075444e515fa46205328adc0510212053a532c21f2195287e2e693ae916b06cc45a81aa92cb4aac4c292ab12ca136c8a04965943e259437b86f92a1e29928a8c28f14814506514872b14d944f6047808d011610dc21d87a10ec618ea84ac5c3024a17923c9d01f212a40620dec793037944d61368a409d57193c7555131887a52e2895c08f011a4aba4b2c96514e5446e22289b8a22b15ec95c4deb89b64ad26e0c0bf01660dfa6decdc11bd636f41888dc29bd70c4c18b8dea9cbb1d7472e5103811a022c23693aaa1e71e7488350ed867a0dfa378c7850de138fe044808d1c7e26e2873c08d0116439a875c44523e51bc615886f10ec20fa2874c08d0116110421b50e7887a10da6f4c08d011610fc9234dc19b8237a418d8df88dd71df435886eaa18f175431e50b9806200bc1cf50b7805e176c8f58df70c694236220908705f24fc2843c033038e4fa2841c53f0cc618d2840c6ab005e0bf41ce91fb230241a42c781c70a9d3fde17e8441078e3f8e19e8f8f81d602927c3c447050e0cda7b3c67122a1047e1c4811f07493d7689e88ce9e5f15043904f2b8eda446c9c04d4f9a9e04bc5c54f058a623c14790c56d23d13c7e15b82de8cd708cc33586989e371db49034f1583560b740d64f13975604a45a84f1187fe5392782c0ed01ce14c2581c2390d3d2aae5558a85025e2c0a058c0e501613bee0ff81f926cd10c6218873727ad3bd6358873b0e453bce226901908fa0ba49bb4ed9a8e200ca765c7c7088a118c8f94ec588ba129a761c79f0f791bae39d86ea9d8301240554e4781de090271ec11d24653806a4780329bff16549484dfb8efe19e43de4df18b2a16348ee4de18efa1cec3764ddda9064eb26ebc5d50995240602b89009ba70e1c1d2490180b201746eb489d88f60d1448048598b9a1e1c0bc861090731dac3279080906f18fc0e5433b8f420cea021c043299920ce91980511d951f962e6921c83774e6421c419f8fca067c0dd48318216043c31b482387ea46da3ffc08d06be44aa3f2c1d90375148e3ad947689e702140418f1a86d7160477943478e9216543de432986be0c32151d019089a1f92117c7c729d21ef2115d30f0d2906f67148e9303aa3a7a0ddce4703a638f20cfc1d71e0103f601f831b05461a5a000c64525de000204cce0903223b92000c20f068e13cc0cf80990f9a191434c80010cfa06f4194818b00a2035423c87a3235e1ffc221843d0292227401680fd106e07941158833104606ec11794b31bf6106c70241bd841e03541a384f3033e02640c586450f9a1a6434f8051000211e433e902d0c2e18c441b81e5246208ac0a4883301fa208c0de4329902e1f3410786990cfa0ca2109c2131bdd0ca60c5805101aa11e497b9231113a)) (q (ReplayFast.packedGroup 6 0x2f6496150f7817e520c87b531382a206ba987c66922e90a2613e828900654c0e83d91a6a1ef1e1c87b8a92a5d751b4582812f1559215674f8e931d663a8c75388551d514b1e115823f0d314a6622287a10f3e19a41158699047e49fe0fe8dfaa42b41ac10c89dea42311fc442888710ca23cc90a50ef928e06e445388ad223a23e4908841e9e2719348774157a0d608640ab4ab7956e3c4c092812318cd2ade5878a91025e2ada913c11d1e21483e86c8fa6a397510c59447f18fe2026a6f0c44d1c151b863d0879f0ce2295c3bf87bd0dc237828b0c39925c1452e2a388e8a1a710048b950b795ae2ad454793bb1619225e37483f08dc31e1c2ea87a10f3e19c47b38a570f7a225c23986350b1e447c38d86e12479423ea7b806aa10704bc53e4fdd844608645b54fd99fb22d9c0948a7a9fb304bc0918ad29f5b3c846784e599cb231f2790cb71025e30f2765c5250d8139665b7812f19dd220e2ea867111051b8637087489bc3080c8b34d3d8ef245cc419861096eb3ca473781d52aa52c6e011934495c32b8469e8bbd04322c6a4ffcb1d15c6087c547495d9b6a3f645e448fd94fe2dd41118b8a91d7245416f48dba02e0adc1b185f491af1de492848a38682215a44cd2f90c69225e2ea867114ae1dfc3de931b04064612448c6710baa1e842208883a4ae1dfc6cf4881836a489a428c5d50ce23d9c4e6877f09f6447c30a92eb0e764d62425c75d0ec648b2424c67724fd211e3b0875d0ec64a9c13083290dd91f4676b863a8df7045c0e745ff8ed61724327878b288a17fa377c0cb019a03049ef948308ed1b9e09e814300651b1e320957282230e64088434d881a434a150c34d05411ad62a190b68d6708ec72c46578c7e27fa1aac0c906a918c63e688908b4f1b9c8e545a38c7e420a2c0c3f91d9514ae3588de080db034c036451b8f061aca0b3c64702cd145e3e2954a89f7190490744f98e122572076c0ed1e4113b623793d8896f15fc9a444b5873252521aac46528550d4e21e908e84e719d49ce4215872e1ad20b3c7cd26050416319933a81cf03a48f440af8c62504a056c04f110501ce0288148801707b40b34005849a041487a87e71096217c4288881112e212441f910f0d9e0d3c2c0826d053201cc737804d0016145427c84fb000a12cc25b84b5108a3f5c70485690a5a039c0218fdf25320c3c37d8fa904e6318c3b59023070a4d8a039c0af049a041487a87e710a2225c42586cf069e160401f80d9108a23ac70485a31fbe211c16d8fbc80170934082884b10be212441f834f04da0a640568fd70ad2039c07580730016001444c40e79f7a0b7c07292c7008502b6126810510a2225c367804d015e212c42f88a510920d3c2c0805d0966452c0398e091f7a039c98680e51f5a23f405688eb042a3d3a057c6cf0e620a642768a630e021bba056d05f03423ac4772804101fe1f4a005c6cf262643d43f38851112e212c1a7858100e6001425988451fae382498782db1cde3f7c06c80ad0a2e002a039c6cf2626214444b807311ae145c70482db1fbd02b64b281e3015e02b42d18fdb01f20d4c27c84b31fae160c2b183550b6e3e2c29587d11c110d4e07c81e312ca002428d8e09205e0b0c1678f8b1ede093401f9313109220fc13b83171f520d4c88291611fae3f74259953b03d63b940d08f4e8b4702b405788db1146145c36385a30b4e13e427d870f0aae156c32b84b11fae50547ee537581ae4dd2249c48709261e8a724c75b1c914b4e3ac87612a512b86570821b04462e02570d2d315c1563e0a29232ab1b19c43208a5d26b2483aac5c44d2b0156263b1875b27aa18bc7b9558787f25572a7fc15f29fd55763e3955cab0b19342de5583a2fe14c2ac0c38b1e4555fe71191950be1541e3859506aafb0ab41588748aaf7191c8b8519f8f024f041ca846d233d55e626d8c22aaef0ac496855758c8e482aab9ce17241d4e0e2268e0b03a64a0a9abd1ad252643f287dc12520fd224632293828bf711141bb935689fb08ac2db869486570d8480b843280d704bc0ed401181a600dc03587e7101a2244040805703ea15fc19585fb21f600440b5829f09f9211e425885f108d55c6ab880cf0cea08baab8c6730e8249caab7c113073d449e24c82429d9b02148934e2d9d9a38b4717556d87fe0fd40a653af8d524ebaab5d0b9098d55a6308810928b950fe0af943eaacf0c0c1355565870a0e9a1fec70907f9558e16f836186c20ada8fec1b90432113486591fd1c1555860dc8e0aaabf118c899555daa921ef2aadc45d2a924f52aacc44b1c15554611b9550aa1339d4391844b2a113b163e3843d1d8923961c588e49f5f19c47d755578ce2175491055558c3a301202cc05900ae065a56ecd2f15ba100e2019172aaa751d4481555186fa12ba95fc5c10ed64afaaa7c1911b9155361cc839725c1552e3be866d0e8a1ee2aa4c7c70952129c6ff87baa3cf16348f3549780ca525aaa3ceb31d523a346e88e9f12263a9276bc1c9039e081431a4ecd812238b4766831b1dad5516263850aaa870074016814aa72f02e49cb5541805a00c490c940096972d2c630cc61024a04bc5584c619612048c630553f8f9a4bdaa9ec40720dd54ee2bf85fb09f954e63be87bca2cf459c3de485581c211ec20d8854a22b021c88a553780ae0d0c87d553583fa) (q (ReplayFast.packedGroup 6 0x310437c933f1895038641d878704a61324448844701c20c442208445112e04640968243118204cca0f8f070436087c5534133888e11145a08a771686088c30e86f910c104b644b8133041e04b2099c83b0882224408c844701c21114188811d02660ffc794875103720cb462381371f52106c4f84119839e0464017817e826f314c37c933f18e504ce0708447099220ec3c3844516822d0c5a4865d0c3904b6220889110760ffc48d817903160384223889704a604dc2f9812d02662d145a18b470cba17f2099c30f033e074c19683351d7e3c5c78580ff02d2010412791c2825b20ec0bc811d07fe06a422088911236062c223825301c20c4409b85f3061e3b1c78080ff02d2203c403883f0266112c49581b9033e317419a812d04f63cf2495c0e1088e11145a08b430cba27c2099cec701fe3c0408e8f4907ce106c15e8f451e7a0cb40208a310265246e37d81cd040648aa44bc0e1112e246c2238ab49237111c12994769183317ca478aae912f489c41dc0e1026e111c618417f8f0e1bec0e6919d019608140bf8203112e1432070c11d0f4248cc07046898c06108c225883b28161882070c44501c21a24696483b8a660ba438991811a551a862cd861e8d13111444880e1025e2dec2e18311070a1a24136942f10021b045bf86a10ed21d5a344c445112203840978b7b062244bc43488ad11fd0386344812f0f4204749198137197203843448123025e1e8408e9233107522f637f88009077047434084db1e222bdc89c4815a6123652344c7a1023a03849198137102a1a247888b56902b1dfc26487a1023a038491983110d121e7c5d18a830446171430e88650dee44bc13691f909b64e222e2c8c9110a088c2e290ae8d1304a40708137023a1a2499f883b1e222054545483b96ba20563b490d48d13224409b811d16b23c4454340e181c204bc344889117711a26070812f0bfa2e4432ec6f9267e2f12070c7a1023a48cc0708ba88c3b1e4447c88cd0f3e27c42e2c59b0d05038644887a1023a48cc0708d848257233412840e18622038409587a1023a48cc1878d51043e06e4012844f0b8a44bc4348865105a233444291ef28fe120c06b91088b8b087c0dc8025089e112c1c2879f0b8a1e3c3a687670c3a2324128461d90ee22ec21186890c45171610f838511e223e447d882910ee233444591ef084651fc241824f01f903863d0811d24660c44264889101c217146c181b91745171626487a1023a48cc6a78891025e2ed42fe81eb8df24cfc5dd40e189921e8408e85c52466353c448818b062204dc2f9879f01c2112c0f5812f16b62ed43c385c30f7a193430f88bd211623cc8978791219a09b437b861c83d71e8408e9233102903861878603004a21e443d887711e620b445f88850f1e433423e874d2946038430f862303d615f432e88c1118a1fcc41d8f930452480c99f8d88902b13246c646898e26215a012c02508fd17162e281290d12088c40a8311061e246c3b4878f228623c447d887711163bb4857844f08a2088c3b4878f11f2207402c88cd0d0e1a0c072857721c1246e8038137023a20d42e684d7264e13a499f8b5d1732259c3c3872b29062f0c3558764906b4cfc5d245c5902a401c09b811d1122111c5438a7914fe20d454185c510c34cfc5a545c58b8a433241ac7871236173426b932709d22a04a4187650d561cac5464815823a04dc344812f024620549fb821f088e1e7c41a933f023a24e46308ac70b9a135c993878709d22bf4a4187650d561cac5904835823a1be486690ad13e223e4326844b119a51fc4309327106a2b02430cabf106b1e1c3de4815a7ee24ac5748abd09ae4c9c2e6878715ce13a4a4187650d561cac578468989922c74264904314b204dc0918b5b1746258c3c385cd09d2135c2719483172e1d94355872b177918764008bba862304743d09233062114ee220844718790c4622084471f5904de29d87a1088a1104223813705de13243cf861d025e0c4461d461d91221104a018b688a771e842208137023a14ec9198b668a771e842228441088e04dc177811d09921e7c9198ced0623087c1e0901f250623e422588cd1bf61dfc6b7864d22cd0bbe08e8b63186a04bc9198cd2826f224422281370eda111c177831121aa2dea1e4c2570f1d0c460978c4c85df111409b8d2d04a71e8471e418d970631340918ae2826f0e2c3b685f3061e113441a901f25064b5c47888ef11f6063407f93bd10ee22ec436888b101e205480c8e0b079211f4887880710c202140e989f50692094c070868905de14ec30e85c306224d3409b48358be611341c5901f25064b5c47888fb031a07ac07f93bd10ee222c40890191c1611f441a80850682074c4fa80e10d12194411444c9888211143d0879f099219aa439c58f0a9d19ae3bf86690f7a3e540fe91668b27022419c45858f421e7c2c2887289934a6433581790f0e1e843cf86690f7a43f42648f9508e608ac940921d0c1a41243ff8593220a50aaa22c9150671510e3958c5aa8571c9c8128748a83f06e49755415804e0522a09cd090e5633a29ecc17d023504863d080ef02414c4e00b802100be4c4a9cec38107060e149798c82a69351ec97981492692520a9b1d49f0ff54d2625e8858a68b06e4847c12f211d4cee0dc941f20d5313e641810718692b7656e8c4f1a76) (ReplayFast.packedGroup 6 0x86ca75455d8b96157209bd107026e17f230ec1b90255172e3cf88d6826f100c3bc85cd1a7a04dc64e85ca8bfb17349198d3d026e524c2e5c525293d04de3bc85cd026d15762238007190114ee3d094b889bf08140e644d990f222ac4a344cf90ca171220fd4f714c9106e85090a31bc10cd691285e884a3180c802844b1b524fe4a064215a466363a09bd1731066183a095c44d10ea378208cc385160a360c658844d24c10386196924f0e4d001e09b812b0232001c070916d0df24cfc2228d4283d71dfc25e88490a19067e42c81430fc904de3cf889101c204640038137033e41ac431911d11720e1484d874d0ece528c0dc86a1083d067e8358865110a21a446690a7213635bc2258767281504de08c80e1000e41ac43588fb025604dc8c990cd106904de08c80e1000e41ac43588fb0256132409b81eb0f2104de08c80e1000e41ac43588fb10ca04ac00483350f421e7c84d8791219a1d9c37b8965267e2d74a5f81370b8a2a2a095c119000e03842648891088a1e843cf812b033e0cd420d825109ba17348358865110a401c4aa8b55099e42bc10a8a7e899f1e1c4aa900720d621a4466844b0f7a193484d86830ed223f46ee8b8c84a341ac432888510d22334416879f043e429c532844b09ba327c3c38250883704640708007033e41ac434882d025622442678a650835133e070811923262ea220dd1931b090cd61c292bc82672c6c09988592a66149c4e4421590b21f9409b84bd042a527a0cfc891088a046400380e10f3e067c26e8d12833f464c8358863223a22e41c28d2716ee067c0dc87870d11067e8358869115a0e144a392bd192104ae08c800701c2132444884450256344469b84dd258634a2095c119000e0e14070889102560cd40dc819e866b0464070800720d621a445684c911222e2c5da84dd128e2e8a095c11901c2001c8358863223a22e41c284c90f3e107c6f0844b066a04ac5c58b5b09ba1e1c3de8ba30c9a42c219ac11901c2001c1c28891033f528c855416982f20ffc91d412b82320384003906b10c644741c2841f089647d4434882d117213243cf81df02d204ac2ae8f130c4105a6174877f0f7a193431085330e2646046ac412b82320384003906b10c644741c2841f089622e4264879f09ba136c6b385c30efe5032003c4410992340c0b4812b01c204642209193000e2d9a0b4c12b0882046407084452326334a0a1c4bd293d04ae220811901c21114095814320ea320a0a1c44101c204643d084450256276c4ec8b630be60c3c1e0933f19b21da4379878f215623c447c939d105220744668155159e48cc09e81432425055610d8199032a076c0f0868701be00ec0b6855f0fe104de9198859097a1b9a095c4410992046407084470f421e7c09b894d129e04ac7ee8a7b246604f40a1815511e221941d2838316a6484c9a44155929a253c3c7901f0ed22d4c6ee8b6c82574844225815521560e943b3812b10d105563a783830f1e2d4c47c8787025504de08c80e1000f087c0038483228622143a79332800f087c908844b0f3e001c37983a90ece0c444344007843e48441a281370f1e1d3c1d28869105a23340ed81e123e235bc34381ef0aee157c9ba800701f904de47888f91052219446681e11ba61a1c2af80fc825b0784048877f027a111c2208c9d015a1b9c9538338823303842648891088e110422287a10f3e04b409b8119187630d461c819f186e48cc10f815508fe4a0c4448c29119a05a43f24155931a262c22581551852407c47c877f06231ef44668168833f087c4a392171ade22bc326888b0efe172a08cc7a10882111c44884c901c204b409b8119033e31c462f85c3037217a445388af117220bc44a861f03be14cc2ae864d012231642b88311066a073c74943358bb205cc8184311a34e17640849030833f04b42648891088e046463881b9134611146248a59026e1e842e69233027a050c0cf831111e20cd49a4901f18590cd64d18a5924250c4643b88bb1c16107c616875512864872129d0b32195067e4d18a59089611340aa8c2c823322442238c75026e04b4223844501c211043cf81b9033e087c1888119188a251c84b90b082331e7c2228441088e038409681371122067c188821f03721e842e69233027a073c08c877f04a618444198f2884a71dfc2228447132204dc3d09233131e112c0aa8441193a1b9c3cf87bb217652fa0aac1430b9a1e1c42c9349097a1d8490786e6823317343d081372466050c22284471322263c09681b90efe055430884bd0dce436408c8c2b2906503a08cc445088e04b40dc80e10eda382c43c887b11e620b445f878d03be188408c855d04a505560aa817912f630aa188c21f0c9a1dfc3de844b21de31142e687e50c1e05dc8ba419f8372432c4158827105e20b4455911d11a222244a3819f188a1a0c32687e518561dfcaac87bc84a713646214137825a13244488447088a0384220879f026e2a945568aaf154e06e410f9005105e20b44688889033f11fc225877f02ff1ef40b4c64d1add04de29d84c9088e31e409680e1026e111c4488c74826f086c0dc90cb1056209c41788f3103622e488e88d10f1e1e4402c819921a21a1c3a6874f0a3a037c32986510c46107c21180870ab22282099d23309be133c9a486e729060994867412d888e2d3a08cc447088a)))) (q (q (ReplayFast.packedGroup 6 0x2cc03e80470a4e0aac25e82b1261651642ec949f243902ce25e8527008e017c05980bb2906143428582b30dc61d3a3f8c3df02f21a248f947e58102021c72147d38c5a16342654799888210ca3b8c7870c221fec3b1874e81c703640718e4c8e9f4ce470044b7810612da2bec74f1dd615f4778474f8afe15ec77b4713839a046a350c5c91a4d194e329867a8d131d94341c5dd0bb600ca32cccd11a8e113468546538f8a1eea328d305178d187e20384a48c3303d4248837e8bfb1a7c0ff86948b8b1f1451f94fb0d3115d62b791e88abb4dc42c791fa8a6f032c2a744d980f2133e11c80fa845b365c9dd8c8083e7343c68a8685188107be35c82fb0e4507960f281ed03ce07cc78141e5845a07940f78ec8845b08b475e44c9888e4b62228cf3321ca0fa2038c58f00e1113e0e385dd023510b60468ee2883f080c21691848837034c1b54403816e032c2dd43f388ba10f4219434ba6c6412214fc05f008a3b6214dc5d50c1d09467148ea706263aa210ed477151e04bc55a42158b9e17740a541b78f7637fc3de417f8f020fb2002cfe11ede3f6c7ea80051f1505ae4a5846307e655220abc2fd0be9055614d8570826f0bec35c94c282671e043328a3e825b0bec1354127aa8a1bd208cc5c90c9e22da012c119000e2f2426480071122046410e855d267e11040128d050f42049c6c7812d023a0852096cda90372106c8358ccb10d220b4865821902662c7a093cda903721e7c2f0812f2a0a106c4318869199622e488e882d0f0e0942012c8910232001c6d78025000e046418781b920a500962ae8025025e087410f800711220464220806b1056422c45589472a0a33fa012c21d043e001c44881190aba11040938d8719e606e420184411122001c08c8b0f088a0874679812d07fe246c0bc83c10aba13242f9879f061e00947808ebf08a2113c93f824502d603441bc880d10b63c72096c12b1975049e10e8007112204642ae933f08821e843cf812d024e055426e813682ab0e14091840324c211346634137843e04dc0dc8cc72466113408e9336826f173410f9233023a106c566877f027a073c0f5861103363c1a093c12d043a132400388910232157499f8447088a1e843c38127026e2c5c71e841e826f1e7c09184cf20d5049e1ff8126825b22442208119000e33fc10e855d0be61e7c187812d15b204dc3aa8383070e0e2464587870246133c1d4815702aa22220abc123043e133c1d489f713f642bc241844b068a05fc46488cb1052206c0ed81e1032a06dc06b803f02da448432c880f118e14dc3e94155903a20b44668154826f048c4fb821f074a49844348865103a20b4466888503b6078424181b701ae0d1426e8ce32a5e35bc0cc865100d2224a096c4410232001c2ae933f025a0e0c0998c8a825b1e84919811d0b9a110408c800713fa27e410e821f0aba4cfc09983a5191621a4885882d06d204b2099c4dd033d049e099819e823308742ae933f0992111c22084450f421e7c09b81570232049c10f87790f3e257c121814d053e048c74c84010696100c64284cf2141100e091841e869705341218fe4853f1e7c4af829f069604bc2e185e5115e20bc5328ad68697257c3cc8ac0853f087c1c1829f0c3a2b4a14fc5c3025e3a42093c11902ae13243cf87a10882111c99f81370ef208742ae8445061e257c121814d0696049c5418a7b1516170c3b892c3026223fc45388af10da44749cd886b2a3240643519381053e215a093c38304463a6c5d28b670ee211342e290af24c2219c43b88871112049c80c8871119a5464341829f145e18621a5c34b0f322d5a1a5c4031d360e141a544038f3229e21a5cb5314f63f6420082231d31046610e8157112213243cf87a10882111c99f81370aba111408c8b69070a2e844af8243029a2a1c111812924c23a64226840116b104663cf87a10882111c99f8137043a15742648891069633ac3cf895f21a64bac08c434b888e1e7c3d08441267e04dc4af814d0aba04bc0ab821d043e111426482431d3d055e44884c90f3e1e842208447267e04dc10e855d088a055c5da8d83277633ea0abc79f0f4204dc0ab895f16d633b40978243029a2b5410c8e990802321c32e83a482af1e7c0ab8ba32586257c82141578f3e06e41a581570246257c58341578f3e106c659840302ae2c1a10ec55d267e001c2648891088e110422287a10f3e087466b8d3716fa350409b8d2906975414097865c843b087444884450f3e1e842208447267e001c69d81371a4e33545bd93bb0ab908760038445043a351a177d471234d08763cf87a1088a1104223933f043a04dc696421d8aba001c448844708821114187821d05de33740dc8b8485df0c3c2228441088e15743cf87a105de257c89d92c285df17cc1778947115e22a440f88c906962b3ca1886a08697100c344421d8f3e15d48b985c30bc233745c28a0f17b213644a3860323ea229c457834b117220bc435861f112a01acab286510ca61c4c10e824f1d9915d62f085f30f421e7c2ba8819119217f41e086a10316100c56e8cdc8d431a84457882f10d644ec83583a916c6055456746a1a822420c4a345fd8bc21a241c292c31d3617f45ec468996c60bbc627865d940a251a2fec12f082629f22bac5c30bc221dc45488bb128e187c5ec82ef0c9a1de42ba86028b97) (ReplayFast.packedGroup 6 0x1264242954680130154448801100c6017c17082e504da0fe40048a2110c240da062c40d0021015602a870b1441015635980550022031c05a870b081a09242dd405591221acc00880c7018a02d4031806100be008400b814900aa4bf4385885b0b764ae48db94e105be1f34051891d0f464bdc83b825080ab008400b814926aa015429482249123017c008840500c6224243dc7c7095d21e6149833e90eb1f3432292308d67508c032805f0a631c2c29842259186017c00886b30c8a21d4008800927ee40dc50b8879044a26ea43cc76b001251a44a94875a8ae0042438c26d269921869a689ba90b700440048a15081a0fe420293f71376264c3b68a01226e285ca918a188bef20cc3c545c780c2017c010801702a206a402a44819bb20f1470844138b821d5a124c01100c2017c11d81b0848f057c1c193b883cf1d243dc4011801200440f387010e16286a0f3cf8d0022298206dc0c7016a079a008c24700221c2c3848a208023091c06380b500ca017c124853109ba136c2dc80db002229bc49d8a3512d2102c2fc8a451356273c129c383272109261238f5f1441091e3b48009018e02d4032805f143a1c2c29884dd09b628d42dc878f11e222a447f907d149a2914330928084531134a5d901881b700441ff942309ba036c51a41e789b616e206dc0110812273c06d81e70eda08a437b878d11e2219485089aa8453178400b802102a2017c03081ab00ca14c47bd860d0fc229120fac06300be0a2c17041e792da04bc4d540db81b629ba098c7c5284d036e2098011917e036c43d801109ba24b206dc1e700be01840d8820f101e047450580db0186018c09881f5028a25142e38229130e0f9c724932d0896054c4c58a2b04a62672114c20f1416514c43841f58022265443089bf10f2083c43d8a0b018a030c22584771e3610fc37b81f4826301841d0931309ba21ea06dc011207e018402f8a3b101e06c40a2820f1362092406d89d50262112c43a4131823a282c81f914913a9036e4b9814513620474061806300c23924996815313f228ac83589df14a5004645f903f14160194030805f01b600444d8893d026208a440781b1023a083c98085c30b82294c52486610c1908a681f8011117e24f40f3c249112d04c6061806300c2112c1f389d5089a27e4a56843f1c8204740da952b12e6548c524813114b24c84802413181860084a89401181b622fc50580c300c60184010813114b2004448f81e708960f9c491844d124a10fca898e4083cf29642f080c300c6018402f8021002e216c4989023241223c447d88771152222c0a58919295a24940e4847d217e074c6ef8de11e1e237475f4011826229642f0880f023a079c83f880f118e017c03081b11416030c03280210022112c114860d0bee11344f187c5147e1efca9c8e411cf61d6c41b952b1baa18d2114c44b1416031405a8229138211344f18fa31c8108a622591ac8023083c45f887b14160194031806100be091c76f8fcd1f0a381411486f71e0a14c47348f7b00223f42114c47f110e23cc11442479416083c23f888711e621ec06280c308ee10fc0fa86f704531e3478d88330cd217da0fac06500be1a4c29841e78bc22184463413181b622fc09881e7041e225c430891e83cf19f406180b503ce091c7a741e780c2018c09883e7089619f406d8a0b03ea079c994876709024eca0f3d209133504c633e813103ce07d44198481045115fe226847e890322fc505806500c6018402f82491d8e3d2c7a08de522ca450a0fac06500c21834407864d023a424a0f3c1310fc219f450588bf018602d4032806300c2017c482824712463b1c7a58f411bca1db480f83c5276623ec2bf81f51116402424041318fc2282c45f820f043e256c44b89230eda079a06dc8bf10f640fc505806100be230408e80db035e04c2114c833276504c61d0802300ca018c030893d00aa04c40f3876d0ed2248c49b83e72a3a1edc98841e78f1e23c4454952311fe24ca098c06500c222dc30a89230baa500c49940db826204bc08e867d0a2a203c49e80db10b624c206dc06100be1dac8118ee51c1223ec44588cb03ce036c89182289197018c030805f228611fc1b4844b001d23068c988c0918f018498948c1a07e22fc1d085e100c24c4c49e48bf8316030c05a806100be08fc04c46018c023b9245bc06500c60184724923c9143018402f94e0912f01849fa487b912e030c05a823f141640fc43d8897041e018403183e70896288402f81af023a21849089036912f018402f889690f7018402f887b112f06c404c93f690f7030c05a823f001226ec107806100be06bc43d903f14421db45058021002e05448a1806300be0da4448c28f05bd21ee08e903f14421db4505806300be051481b8383218a442c37b890c90f3018443acee510e33f3c03183c51f1521863c0932890b719a4940483b8d621cec8ea4835887a11749f3955a90671dac3b689c0903f53a4aae481b881a5542407c05f00c206ba403c7210e4e0d7c65047fb86ba212a3a7cce10b3e33a2110c221228603740cc457987160e146164265a7a244fa056d4710bda02b2131c08b208d02c62bc80b081b3036473680e51cc1036606b80d91f7502ce29384bd05960af402f80b30e9e516428680c1019a0adc131826527c655023a7c2cb057a2002059c527008e)) (q (ReplayFast.packedGroup 6 0x31ac9d18b1096831e0423a866f0f792c866b7859b214d2c6e31f87a2962f173430a4b0789421634582426984d21c92582c5cf0c822c0e3e8810b0c752bf688f90c695ef173c3b2495b917e256a235c473019d11a6234846b019d2bc6012833c91230e54448491995ba246227fc14709fd2b9e3248ae70be2134c3734ae789ca22fa448c8910e712b7602885f095ab014c9364ad38a462682567c10b039d2b1e4a585951cfd2b0611c8968957f19a42e2469d8b924cea27fc13f0065117e1fc89650dee08ec03d81b102ea117c2d5909f0d3a46d427f917e88bf117c1ba8060955f22fc556c6e713412a9e11e8aa587f20df42524a258f8a29142d58a24829f18fc0a74a9388b650e2541c39929a917163e285c48e8b1d1c3a280ce950304240de43f7851a0fda53bc52b1e663bd2426c5d7109929be085814a8003076c00081de80c308ec030429b8cc20a6a530c6470d3d296632292ee94af04bc8624a538f9a4ab239fc73d0e7e033a37ac6f523b9293639c83f0949346741f8443188ba10f43c0894b1cfe10c492f4a458cde46424a0c5bf128128ee111929e946b086ca1f4a31873a5172517c1b9113d2126424860a868f0d1c3dd4a259606033a510c641110517162e287b8943b19143e285cf249628ac33292b0943720c40394a1980220f9a50bd30d067128561b88379019d283e05c836300fa0b82505c7c50d363b6c8b34a05817240e24fdc7bf03fa1a324fcc1fb030d27de05d80cb047d278e33b80ce93bf26e449e49db8cde1d243df41d1a95207443378a3e93b31ef49f287ba902f205c7a342478ee6091a4eac44d044642a4ac049cf85f61c9a4e5d48722992706078807c824f1d7c3b18126937f22849ca49bbaa860ef24dac45d0f8e4f54a1687ba936356247f38634929f0df44a749ab847a1a7a3f8c73703960e749eb40978cca025a004c0090fe102b600480ac885b002421642638012098a3b8c0090ee1207e004881e8d130024344468380121a0a41ac0091069171600485c484cb002413241b7801206da144c00905111b9e00486e69347002487b46ef80121bba4cec00922c1266e0049356932b0024ab8499380124dca4c8c0092a59263e004954c931b0024a86498b80124a3a4c3c0092a8125ee0049288909b0024426497380124eb24b6c00923751fb600487ec92d30024949496380122a4a4afc0092119256e004949892af002484349558012484a4a9c009227d253e004915c845f0024117494d8012326a3ffc0090ffd251600493f086e700241b9493d801253a249dc00929e924e600489ca81ef002407b44c38012130a49bc00912ad24ce0049506926300247d2492d8012522a495c00928952496004947c92470024a41491f80124f7a48ec00927d1246e0049218923300248b1490d80124b82482c00925cd23f6004915691bb002493a48d780124a121abc00906ad234600491ec919700248f148c78012413a460c0092055033e00480ce8b5700242d54033801200ca45fc009203922de23691ac914304bc0928aa8912f1adca12489184020faa43ac38f0812496a0b4c39508da05a2430c6652441216e1ff919e9067199451594610c711bd682b86f4901f06d452b480987ae280a3fbd16b0c7112e63c084b88d6718fc332814f09fa1d6c32b4691861a0ca41ae87ba8bef1ac499e45c783724254294d2251c151006200903e897300242319586893b0134523448b8f02557a217c2b10a5505ae221816a885300243c0845923321ee20b5c0090f0205aa20dc9170e41103e3ad84cb0fa64692176c2fd276a4dc214bc39d02e6113a075d4b501d60dfa12ac40920b50946128842f145909462a387b70e490926910875f03e9089608e894883eb190c2a3936f101218e20e3c63f0cca1d7c3ac86350e3603120e2c0092005053e00486651332171406240db8e760952062c66524dd030e0048296816b11bc3a187ba814f190c97b4097887a4d9c0e381c52a25019639d92f480c31034252405f8cca491a02ac6710c1d008e85a8686804310bc0e64017807e0c5c12780970fee0bb2008d1c5030500260088009081e40fc004c02312760044004840500c2017c04c80230042005c0048011080a22840a580c3016a21d4120400980121cbc51284db2845002600b802100460524004801106ee015448e4063869e106a02ac01100c2017ca70849d26b5008e0628a5900ca29bc06d86f700120044030805f05b20ddc1688055029e23e446680630352490c01180a680c704740a788f110ca005c05a80a303160044031806100be28d40a284b9106608940fa845d1f9e3e2c7048ee5085239ba112d117135507d64da90a11315015600480db05a20b64062806514de1bdc0a788f9119a23c445485e1002207d408e924300a907d685f8a44818b0314124414f802212e42fb40658022018402f806504764fba032c011081a296453780db0dee0194030814f03ea225c306820f2b0907d6992876d139d053e9aa88c681b7547c0088021002e1034407815109ba508a063c2932919029e3e3848a80ab00443e3802314b2122c2e3400980aa0024008806300be1034172400980aa018c02f82e500aa002444886b301b6017c06180b500c2008400b85ad09ba053c0fa80a7018e1a449ad8919106e06f2063d2fd002e00840a780110f9a018c030805f0f46) (q (ReplayFast.packedGroup 6 0x191c49586850d3e04840f943db8f8a1e043dd834706b20ab456a8a0e86770024643814d07b5010e021828b2af2010c024cc870012320c622404380860cec1eb86f70b0a0124004846308da0f8423994bd0486162c16b935b216d0f86021833b07ae11b423984630012321c00386f709b652f422f956d0c320b5c50b41f38dee136c0039459188a11b4231844b07aa147c1b481f308fa2214443886511e641ac5be41f38f1207cc66d433b8092321c19d86f70d821d7c021846d08e652f42318475000e00244b283db0a2a24cc611858b06f247a419e87a107c2080452585aba76e3f5c6398bba87c31d843af878107da046c1f081cc8b1751141ea43e18ebe259437b83790b56033c3cf87a10ce622643dc433b8012321c26d83db009300240a64043800e00243c086f727621b043b0804306761e7c02483e107e20804611858b26d60b822c5c37106f24c5c8f4833c87c3321c37b8007058e0b041f084e118460cfc07680a50176560a1ecc76b0ed22d12024c04307f201240038009190e136c622945911220f641218c4f1d6a3a7c75286cb0b16350a448c6f709b6010c1fc86c10ec201240048c87000e1e041f882c70c33090c9ad8a8a86771bdc36087610ebe001c0048c870f020d1c3de87bb189602e406480cd055a0d7c1ac82010cf60b8456a807d09b6292c48a833b1845010e37b86c1276201240038009190e1e04a63934b04020ab44489317068e1e7c3e3824307b6136c2d582e7066e010c4d345ab858616ac8f490ec8b5702ec07c958287b731146278eb080931bdc6438009009225943c086c10ec250840288a4d02120f6c1308c4b05821e7c19b85859846117e64384db17310126360915b298d002664380070f02259437b83ff0c321f145a080090502012403d845f133a11cc23685ab213e1af448684d10a2646d4a3889fb2909012630c800900920f866438c3480930a4414583ff0f022594abd86bd09aa248c5cb876502e24f4c1f584630891002630c87c516820ffc64380070f02259437b895900f6136c00482e3133a1d7c156846d07c216ac9168b55035e427cac18c910092161419e49598c321f145a083ff190e1e044b286f712b21ab458482ad068e118c23683e116d23244067866d186a259432385c496d31bdc6298685889255ea30cc6850c322ce61459578933b1e041a387bb055a0d6417246198d0a01ec1ff80070f02259437b84db05c60ab4004861902e2531c2318475184632440678b47036118664b2893280131bdc03d83ff05c60aac4ce82ad16d22594814876509c2002488693ed0d06413430c81ac8d0b1a1435e8c8707fe1e044b28b39172e135461a4685990e1a1461a4b5585ce18640d84b0987fe259437b8a8305c601d44aa4685990e001c4ac87610ebe31141ff878116aa05c454194c7055a118c23a846d1612073408d811d232633c484d86850ed235ea584c64319361e8c3d7863710622c2264dc9650dee112464880cf048a50f40a981ac99230de403c82e696730e6459c4c878dee1e04158933f000e55e41ab4c858bea460462ec7410a9d2f66a38814a944b04541f5496d944a19b42e243578d524c8c25e93c4800f25b4003901b12da0d5c26d8bd9000e0d5c26d896d0a37510c63e43578a36001c6228c5d1665001e00384dd06ad320e145896286af001c4b684db07420d5c28a8c7398564e8c40a496398524e8c9ff43d585ce0f54170435792ca1bdc1ff817900f63c440d8943b09c213444b1835716d2469c638c6bd28f5001e28d896d000e31ae2718c3598c21be461a4c619d1e36da625c78107e20ab41a3400792da146c003828b1731001e37b8c5d0d82532c356804d12da1e0437b86c1246a2d4ca508c4b1732001c19e833f06e252f48ce93c0989719c4624879d1895317626a8b5518b3176458c4c5387fe13aca80804703520b8c17382ad2069313e1d08b4b0df226fc6a84c4b8f024b9498387b892b7135c4ad4c498ce244b2622cc550df231ea61acc351abd310e2e88c418ba62e5a61dc72f18b530e63968bce986f34843978bee986b1cac6a54c2d8d0618d24cec9651339208e147882298572c94579872b09b62bfa614cb250e5a2a7a5ecd4cd18452f0e56b8cf1226e33f25ddcc5b18fa14d463a4bb5a6f62f124b6c78712ca1bdc35591f916c640a49d887ed972e1fb44b684c1072a201a5cccb870df22e366af872d17f1146e37b86a90562146ca3d8b8c972f0a441408032971b259437b8a4127620a440194b8b8b521a6a1edc7610eb22e2c4aa401187b605ec0084b8b82120fc25c3cdb70e5a30822dcc0b9019a16e25bfc6a912b1123e242848e96fb408c66f4b6d87a20f7c0d7495b8d5213a44ad4b6b89fe2642251c4a30d352936084810b14992da603d83ff05cd2d8e355947a95033a1479d81d51ead11861008a8082eb0fec230817507cd2d6e29382bd26452ce60b883ed057a51c40d74b338dee4ec44b283f5071a0a3c36083bb0d5a13fca804b198f0e53722c5c58b0432087c58c4b11843e51fa584c1ad035e01e47e94aeb96661cbc5c34ab196721cbc5cc44c392ca1bdc1c684c29553529c53a4a8b95521be45458b09156242245884aa994fe2aa4575908915d12ace53a872d15652d667048eb103263d3a5aac9650dee246e26a891a96a71ab41a54b478176032c1224b459af6) (ReplayFast.packedGroup 6 0x264420a82210486138c7a78ae113fe510c1a882190e5632fc64743519706088c5df4221932232c43f681210f1623e440e88ef1162299c5a98b6b0d46328c64b8c3116be330c56589d109ee1b4ca8194f3043253c409193610e660d4439a8195044212b45344b6b8e56138c6544b538c8a04843c588ef10da23c44328b5316d638e439584e315fd2dae5d88b83151e562c64d8b7096a731345a78ab52a1e326c61e4a6798fa333c5928cbf178d2646145830f19621fb4090878b088e25446698b530486138c2d98cd509ae13a44c88b6b125a0edc16c8f8705f22c145338cc916be086c4ff4a6791de22c443689ff18d6086c533941704462dea66acf3f1eaa3d3c16482dd1e86379c3f7851928b23d4a669c95109ae52fc2748b6a96a7111ca764abf8d522d4a522c7c51489261e3bf8abe83d707aca2c40298052261a266c75f09990f863ae83e08043080c01042ed88820bb2245c7c709152d060d391268d6b190c35a47fb8f8a2d023f2c0830fc910ae21587fa8fb35494391405b80b61f6229cc0370a71017602e911499970374a9b4cc7871a41a2276c0c909d9264e0468992932325444c84cbf8eda51a2266c4cd255d255e89e895686d71e7c8af434f869e0daa4afd0e912bd25169f3894499671c147ef4b499ff22d22658d33f279d327e22094ec993711048b84c9180a2465a093c75b024d322604f8fc2990f0cfc19e8b0786e20c32582cb050aa2032c0a98b0687c31d8c1f08a2a99071d9488685ed2a0114168d685170f8a19a44dc930f0cd602dc8d08505257131ce495869a98d72c746ce8d3f1992562c6814c53831e3bf2627c28d00a20efa3f8c02f0a121fc2272c4e5125931163e2866a91af11c423788d68d431a846924937881224b449b4c35880a110c3b185d30ba2030a49ece750cee24f259ccb0d217e2c4a599c77d0d110a16142858a8ddb1df43764937926e00b4061412192ca04845998bf7167130be3958d20985705144614bf7851e2fcc20483bb027624ca5f9c39107262432599c12109b62ccc5f986509667001c5994bf3824213745f9812109b6407c47888a9125220525f9c1210a2a30aa5e1c15f138d2eee3c7914311e20da44149393067d2ed60d88a0f240d16d65af8bc7167a2e0c2da8b7097330a340a0924296ff136c40a46ed8e8e1bb25bec64d044d2da63be814e9673048426e812109b62ce428d4b55836a077259cc12109b62ce25a2d07d17612ce60038b3320ea20540978650966732ac3958cce961317045d84ad595aa1cb459e4ad5a7fe1cb4097907517a92a2e5258cb8949b36642f145b1a35a481487e45058b6214148d6866921fa45bc3064a4ba6f62d7a50bcd6b0e563682507c1b3021206c24ddc3831911269e10387bc933b007413e9516818f111c063495b8cea13ea4accefb22a922661ce8471038210ea448c76d185d1fb63b487ec889f0e7422748878baa495c31a911f26b21832442c41f0406054c1dc47f18bae5172365c763072651722d5c239019d162e1c889ba8243259437b86cb024216143b685ab297e40a43b086ad248a047427f90ff1aa1048609086cb000e259437b86f9199a162ca5f90290ec21ab4922901f023a13fc478932b1b211fb63b5876d197d0ace04a82b28d97048463581210d9631146a88b910b0a0e0c30c471382e62d4a365c1210df215d463d4619825e4e7a2d5cb8d0b171be40908b868b0b001c6514575976a3642261cb052495117e22f8bf30e562fda22fc72d0e5e35221f0c66507c110a63978a9e87c3107c51f43db840a1fc21ecc4d7072213fa1ebd01f11f6222c47c88cd0eda429c10f845308aa450c34385a10b3a43821eac64909a60bae3739232857b07340de4121a67e0482159c1251c5107ce3c788f111522194400826d1ca905ae8d6866902ce24f2090cb7f04da001c80d8077a69a4f24667404991fe31d2021c72d18f900261758792800f259437b87810012001c35584d709d2248c3b293b1117d001e00484dd000e31ac00440078012001c3c086a912ca1bdc26b93c50566256a004c0070f02259437b80090d5610bc8fc9029276209b41478291009200bc1cc87650d1201dc08a94d708da42142fa91810e82153c26d83d9008501de3558781009251c41ff817115060af40d740498d561fb2004c009051e0fd43c0838d0776130c028814b02120fac03b8965190e11ccaa1804902425334abc412187ea1e041c6828f0776130c4118051029604241f5847508e61e843cf94cd12ca2ccc49585c50d3e291c29e407780125334abc8009051e0fd41c684c312ca05ac121800710461e7c3c083bb0dee01440a5810907d60fb408594cd2a86416c18586c10ebe1e846438b3325a6048403b930d00fa45dc05d853a80ef259437b83d500ee476421441218c76385c927807705863d9461086f917f101de37b80990a3e2bca024c665018a18fc34191130c6900260048b3900920022021cc450f1e23c4432912f1785002602187c516821e044b286f70242002403b846d079e0f5c0f9902912661d7c0a7956d0e2501de37b812109b6010c3e28c870f021eec1a3835f06b202e415682e100ee07cc05283388013048426d8515008600243c0814f0b550cee34d87a10aea0cf20f9d5790243010c3e28b410012321c4b286f7188a0cec1fc83db08e611b46278c352af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484795876d0f1a23c443290a1008223bc4368383079a23ec44588f9119a20a4396872b142e2e746b881631ade2d34853821f0c9a195432784530d0e35b407284a111262d52081c5c927350026795876d0f1a23c443290a100820e0c477886d10ee00242268de10f260f2c081824f04ee202c09a416388aa058c1e54941a14225049d240c7851e102403d870b17ee0b9c0638dc08d4334c435049bfa86e252249ac951248a228626b84e91259217e0a287df8812132239acc4d0eda1e3447888651706041c696473389aa24b21e1c121078634b43d38d328dbb135c27485cd10bd1b2e45f8763147a0be414c92950f310a9652d91f112dd089610c8350831b1d6c51f4013831a333c0c693c9054a06340098025044a0a1c64b872b15962d7c4e98cab0432138c5dd812519710a96152818d27910a960c68013004a0a948a88287192e1b2c5af8acb1992333465c82230ed21b72365c95111410a9699f8013004a06341458c9718622b2c5af8cc9199a048c1118769177508960908013031a0894012830f0f121054145933f138e1cd41b48fdf1ede0b6c1628e091f1600ec1268277107a43d415289350ed21f7a112cc97031b004c090876d031a1e2c4788865137e08944fa8c7d22a21b2c87e85b10cd21f142c489f70d36191c61146cb8e6604843b6878b11e222a46ca86cb0b7e17945928125178d1cce2e683dd0d9704843b6878b11f6222c47c88cd15c211fc2258db313d22f1c6b7838f1cf6193498d8f370ff908964df818d0eda004c0128733050e08946ca8b2514222f1a112c01307ba004c3998287004a26fc0c681210eda1e2c47c88cd15c2334c27189510e16135c27486cb044a2632399c013031a04843b6878b11e221943c4841518fa428408e913911861cca4facb251c722f1a4f4cb251a1228ec6d949e396b21b0a4dfc18d1a8924a64fa83ca901f306ca3f8bfc8dbb04945dd46cb971e2a345de9481173506363b6801302421e2c4788829031a1b2c36e876d0e5a4ffc6148c23167a440410c81252796076c321880e8dbb06343bd46cba79e0636009818d02421db43c588f1115226fc14780250b1624a447d888b10ee3bcc365828f20521d84922811d0bd62c344f48ba88d971c2c365875f0ec21d643568abf248a4534ab480cb0db91b2e4a886cb102a33c43bf84e709aa254a494c9bf02421db43c588f111522e0c57189291a591b2e4a880250bd60474264924505b21d743658879009a525a4dfc18d12a2004c450c5cd19a613a426b86bb10bf24b498d418d80260634090876d0f1623c4432885f02421db43c588f110ca1cb439588a1179d06360c681210eda1e2c478886500260a2c01289bf0eda08748508b4f13d22ad210ec21d28ee2c324dfc121031a004c14583dd004a1db43c588f110ca1cac4508b4f14ce510c5dd811d264d2286850811d264e2e740918afe831b04843b6878b11e22194626818d2141217e39693ff185251045e7477b8e5a2fba1e1c4e3185d089608e8bba8443261c06085b083e719e44f140138442004c0f98cc1204623c4454907d196d07ce0098da10442004c0f9915102421fb43c588ef10da0a3c3bd8121161634ac6be958b19de252408e94ff04322e9a0f9c013044231f40f9801318fa1e2420a822102421db43c588f110ca08941e1944116490f0e5858a691af90896abc801318fa08840f98121267e1fb43c588f110ca004c63e8221227242820f9ccb727462b220c9ccaf09ee32d2009c121032645443f6878b11e222a40098221197241f46614193802608846618cb916be2be48448aa2802707cc009885f22a2064c1128b8c86db17043b683c2844b407c47788b10e5a2e1c6148c1309ee2f0a0c9c85f051e004c0c9901f11e222a445082250d821d845914225a03e23ec4458447051e23c443b8ef311521db416e82d905920db41128b1314222ec2112c15f217e089456b48a1888e0a3ca1b83be90bf004c1108789082a053410e8eb08daf22844df8b42802708840f981210dae35fc586815f14d2004c16a82dd05b20b249ff836d87420c3c7c3836d030a061c9348a03022600b4064929086db3b4476e8ed51bb20d0c7cc80dd1082217c1b641f383e6136c9064af9a1f62d7a4e3c70b1fbd07ce0f989c70e56136c57c49c783e608844e38d7f09b6308c80f88f1115225445f98b23a86e4912508c12513d308645dd49c783e6407c4788865138e510463649c783e608846bf41f3a03e23c4454822103e641f458641f383e645444e390fb178a064c4e390fb203e23bc436958b03e627a44e385c103e6407c47888a9024248e41c0828f28920ef24f4c43f16e1271e1108b7e83e71b5c2e089c713d21c143b681f3156927a60908b23156a0e0c91c49c78f1210540c981211966057c09089c713d23b9a4e3d4551422061c50181fb05b651d236bc221161a407c478886518ca51dc8504193832634ca1e1c6a3247213dc36b83c3138d064e1108c9302421e2c47888a920fa34b2009cefd030e288c00981fb1d76387c0c98f5894d32844009945493d306140c392691406372c089802d005e045406480cb252215543a489e8942351540c38a1103f62d62110c4dd0441299e9c68b48947b22fc17c9318932313dca2c8fd48e6b0cdc19f901714791cce1218ae11e9d088611093ce895b13dc2ff42218f12) (ReplayFast.packedGroup 6 0x4e0048121002604d49e484e312fa04743c8822191e222a42f58cb8826b002461880091516138c009d20d0013004c0048297062a11fc09a845f04aa138c32382210eda04843c688f1115221dc9ff8bc71a120f0c6d0447f852e00243b6812118fa117c3c688f109c621949ff8107178d117e14b8c22862b0a5c004845f0eda004c09081350f1a23c447d88771116095423f8d01062a306a23fcbc7043e4a7c684445f80120a5c63e876d02421e344788865270211fc47c88cd08be1cbc18e850509c62f1c0838b4d1b1514160908beb169a2e6a22fcc1b16764dec10f8c0b09c61374407845e88ff2fb45c0937b1a56138c68f4315889a406418a847c88a70c745a6429780121db4009812108a60a5c223829310be25f443a811d08fe1e3447888fb10ee22a44458ef30bd633ba23fc85f024234ac6ed9436852f114c18780090eda048463e838309c611fc86282970a0a15d472c45058eda1e3447d888b11e221dc7958383218a01042269019114611f214bc76d0012048423f878d11f6222c478882918fa3cac1368383218a114c2718297025e362c8538b4d089611341b48cef08820cfc04880a111ca47ba14bc76d0012048423f878d11de21b447888a910ee31f41c190c508a6138c5d3829716de11346f0929f20fa500c49442978012004c2298c7d09c62e9c1c181210eda43143c688f11152210c08e907d28062ebc14b8bb688ff00242298c7d09c60e0c3b681211702295c695445380121db409a81210f1a23c42298877088e23ec44582931de63424009887508a5115631f917080bf18fc02f40558baa1dfc02a44538eda04843c688f110ca002463e845508a61db409a81210f1a23c4432800918fa428408e89a109d22f1c0908f2b04da1db43c688f110ca42841c188ef10da21dc53686cb27063422229c121001231f43b6878d11e22194229845588aa041c40a445580122f1a229c009026a13746ba8bc71b661db4090878d11f2233410f947f1abd04d66a280098012114c09a84550c8e26144c344558026114c3b6866102421e3447d888b11e221dc22a82550e5a16d45f0857f18391156229813509c61cb456a8bce844314141104453826a00240098025138e048400980090cc204d432a84e3004a114c22a847f18f22d3c9518c3c88ff1db43c688fb111623c443b88651e5642841368ef31e4111563b6878d11f6222c3bd8ba90afe33c2229c91d0eda1e3447d888b11f2233447888290be60a942a18c7913522d3c6b7821f08fe120c343845508a603942bb8803118a500c32f45438eda1e3447888652142041c08e897128062ee414bc77f0baa190c14b8c4927a2150c440491d89c600943b6878d11f6222c47888291b1a2ea4632821f1e56429c5a6826d08960da419f809101420774472c1b509aa24722bfc21f0afd1dee3b6878d11f6222c478887718be33b44728f2a8cc31dec0098009026a198401289c792a225f40a0898d89aa24da4bec4d505262544273898c910f190c44147358c92563a330c1350242138c39a4655804a55ea09acc230012004c32a876d02420094617878d11e223ec43b88a9111604d461582930cc23bcc39588151ada33a41c792c8826b1db4090878d11e221940048655026a1db4090878d11e221944be88c2826b1cac09a94428cc318fc33089c720b6221a4e3c63f1d16474c3309359110e18347c08948937f34b447f8d3892fb047485094428cab308c617901f11f6222c47888a910ee00243b68013004a1954149885f1de61cac4be89bf043e2eec08e894919d126fe6b389bf19cd25f65b289bf1729195632a8009185e407c47888f9119a23ec44588650e56510c6b88b9d21420474919879d0efe2c824a0cd1711fe346a1b6c409247d0026004836d0eda04843c688f111521cb49ff8711a0fa304a1e1d383217d0026388836d00120f0c3b681210f1a23c443b844711f6222c1498ef311522504abd881492830a4c83e89bf19ed1c461b68009078604840098941138e1db43c688f9119a23c4414872d13d227d4388821f1ade47c494f89f122861a1c2bb897d08aa114c7dc47118e5a30443888bde93eb1cb45978b370e23170438849e997ba2cd49518c06938f004c0048255851e09524a0c76d0f1a23ec44588f1115221dc22382931de621d4492ccf120fa33da472c26d1de51c463b6871091ab1aa4599489387260e4426a888189ce00ca388c7930e222392405d2650f7d0f5e3ae832908561eea1b6c01306da00221e6c4d709d224921b6c145126a4f3a09ac815020e2e72004c0091872202c0048135267e048463284db07ad002640583cd026a0f0c09080131e5609b400484db27fe29049bd836c801300249bd84db267e0db63b6878d11de22c447b88d517622e441b68bc48013062c0048575888255ea004c76d0f1a23c443290a110ee00249c18fac87af1db43c688ef116223dc46a8c6d18aa0db463d400980122d9a1e6c13502420f343b6878d11e222a4636907d18c90f3640581350786048456a876d0f1a23c44778829054a0c3c3b6886d07060f3499f84db0aea1a8c9cd83d726f62c221ebcba91b1a0f5c6a8480b826a1956a21872b102a4dec5ce43cb973e2e9427b8b88826b04d4271944282c735bc4409004826b1db4090878d11e22194795826d09c604d44a086a31482318209ac3c309c6)) (q (ReplayFast.packedGroup 6 0xca42fc85f011a07149bb8032921f1e0423982ad07d10fb61f6890f05bd2a2e81a82de84ff24bc54541c7838e004e09987fb0cca004c31f847322261fda0e3c781071a1fec33280131332071c31f87f70d12375413f94c282a71f1406186650c7e07d402f814f0456054c9cb89f70eb6098c51541538f8a030c332863f029e269c35991910eb628ac934815325bd2a461f0805f029e0eec546c75b239e28aa4d3c6710efe220c02a879d134e459a430cb2d2b162cda0fac665038e21840fa818c94db08640ed48c197c62a844ea8c1484472304536822317812a2e0e28af6887310e4219952a94db2b944608b84902f2b9440b8bf094d335846a685351aad299e355826b0e7d017602e8f91049a3dc252dc219167d295e2a78726886710cc101843894a732e43c98cf0947b494c8bd87208dc7111c19f45c79a162f246688b291b2e171c6d740ff8dc62ca202ece111f223f047b88eb31dd23fac7968fe901ba00ec1a180ff03da017240bc87b268e0c6c40b484d909a2a423bdc77b1b9128ee023807c945f17f411f869e943f372c0c381fb0d310dfea5a837e9423522486e49f5a23e4654104863693d3236c47a807505bd207e64c8ae517e2207c69a427584ea000c13d49c98d6e15962b282e289a701e411c81b0851b0a341438135131a496c1c8875d0ec62c1c269498d9fc60cda146c28d2535244639388750e41101e2038c2491eb24c44034407880e201a471c63f26d1230610d82191a81228e1218f4f1cde3ca40ea83508953032405b84a8909b2c7c10f8ae48dc733440af8da48dbf3fb470885191fd11b661ec92008cc3143ca4f891081e303c419f45cb8c0251d46464545805e19042a687d08a0b032405b837e89530dfc78f44a7964e1cac5804095812a06e4715448b8e821efa221c741114510162b387a287731dfc3a0944681870a3c06142e5857e3f7a171c5450e4d0ae65e48d971b5e342c59485cb1b690abe6ea8004853f2f246d28b2919a2342c6da8a2f1b5d030e061840520de4b6c5f940c3880a030c157844325b6436c7bb88c10eba1d841c8829f0572067424542b9808a135c5ec4259898e1842061c0c311c60abc3c38405071a0b8c15c82e507da0964221932f14a623d415883b9198e12460178c58877304fc9a1910d26150b9622182af14a6238c1c683b90d7a4bca15cc2af01861e1c17187cd0572124489942b981860b8c3e68405055e110c92c89c90f0e0e34471844307720ae41f640c3851e0b8c20282af01864b6c837875d0ec6110c1df87cd095e129c0cd82e50c21030e96d82e3080a0abc49c840505c64b6c25484910186110c33040c38f9a030c32289e88953101422183bf20de0b8c96d875d0ec61f3415784a90336122e4fa861085c7122c17142e58a0a013c1d8827f109a1b6437182e48a0b0b9c36f82de85c70b8c96d828f0a09129e22184a685c70b8c96d90db055e110c3b1875d072651745cc898c85c7122c14782e325b61416202844313ea41ba171d1510a0a0dd420282e30a0a0ddc1ba92db080a0abc22182d120b60efc83788c10eba0e4c1c88ca128ba050439f8c2285c70a3c83782e307220ada282ca1f1eee0a3c96d8405055e110c83782df0ec61d741c883610a0a12940a08937097a284250fc28f080a1c041734a1183361842282c3610a0a0ada4facc4f292d1dee3bd8e8293d31a7c34c80f916f1272e75d8c531c3d005e6f18e111c3637246fe8def1bce038c0ea8016938f460c28f484d92c2213401949a9a4a64c1c91149718d62287a494c75f0ec21d643568abf077a272cab4491d9c063f1c28c8fc490f738dcaa78e4c855f1014157481f82be38b2157c2af08860a3c83783bf25b60f623bdc5191cf913962728b1c8a93415c28892228a0b187c25244e58b3e2bfa157c2af080a110c14783bf20de1d843bd875d20be139496d8391053e14142a4881e8a0b1414202828f20de1d843bd875d20b61d8c4034505880a110c14783bf055e417c1bb887a880f023c2a28936855f10141578443051e1412157cb99051e238c96d953d125a0e44202877b123a0b7c203823704620abc46d491d97320a3ca9e83910726101482d877b06ee52cc39fc93123010abe39f82af23ba152406748e5868612da470c97d01ce21e2469cfd5266a3822462d0570db6488a451c5490e4121d61af830490bf1c8c392808f038906467ac8e1f03223bf2421c05117b120e66f78f790a323dd2419cea5031e3b52349c6932221129e8378391094d203e7b585191ed9200e6fa8f970a323e6a3bdc40508860a3c2828443051e4b6c5cc893709aa308c838875d0ec61014221837709a51cce5da84a88d9700bc00f814a8cc332447bb465f871e25245f4805114dd195641c8a868c3f02e40648240880f101c5da861e89cb110c078887a89a70efc0a0905b026a21e419b80a5017248b2253d563094d030e3248443186a17c4269813f09ca030a092cd551726354c6ae8af5194a086c9678125271d16d62cf8d788aff36c46ce84f71ab50ee61db83b9009e41022a1c3590e910a4e149850599220efa23fc781029d117e4aa892325e50f0e469878c862b1fec3c0863f062a199406287f70b1e1544419802f03910c56236813280271e0406240098012004c66741e983d2238214bc3630f7504d6223897d12a20a4c1db81410e65) (q (ReplayFast.packedGroup 6 0x47449b87a10f3e102414784e30aae1aac3868a3d23f20e840f887230e42498c174901705fe158c2b4854100ce481c0cd819d14221efa033cacf0fda04740c586f70296019c03c81a505b6033c3c588f111ee22a444d85eb00ba0354540820b0b9618040c9852081ab038c06a8f7f1eea2afc6c840d581fa09ec06a8f4681c739147418e671cfa395c71b80e311c907c63f6800909ce4aac2b291f90dee1aac0eb85630ad2151c8e382a704d61ec416286950f163d9447888a9117617ac6018bdd166a30140f88c0683af1d043a1870d2556460480b81d7016e01e40c4814a83af05540678a450b75052e54581b080b7030c00492ab01261354273892d051e138c8fc86f70d56016c1dd811d2a86210c0a588db0212075c39194b3060a0b7c05c813883af1d9c3d9860104421e2a02dc0c300124aac04984d509ce24b414784e323f21bdc35582c905ba016c3bf955726362f642df85d9077a299c0e7879f0f420ba433582430f2223c445485e300ba06f405180b703024d6c586405d96ae2d9c3c98b7680b70a3c061800923f20b7416482d90126138c37b86ab0e1a28f41d0879111e223dc454889b00b61c8c39085630ad2017408e83b31446550cabd90850486085c0cb8b3910f64d1c06a827a80bb030c00480930d56016c39085410ace158c9318723051e4aac26a84e7125a0ef43cf805d005a0c1484280b901921efc517867a80bb0a3c06180092556024c26a84e7125a0ef43cf86ab00b6498c8fc86f709c61c343c888f110ee1c8c17487210ad223dc44d82dd05920b642ab83a10aca06140e782a704960bfc0eb89fb0f6a01742548e451cae38dc21488131ced01762598f7080b7024c27180c300121aac02d83b32a86210c48887a50809016e06180090e860a3c8fc86f70126138c3c888ef10da23c445d88a905ba0b6495584d509ce24b435583bd0f3e1e8402d802d12220c1429985630ad2151c7b2805d0d2a19343d887650b7e178caaa405d848601749ad846110c1017654e8a9b28062a5202dc28f01860024955809309aa139c49683bd0f421d0c8fc86f709c61c343c888f110ee0b7416482d90d5628f41d08565030a299c12582e90e3e016c2ef81f504864d6c579805d26a6028c48e8839100602dc068834308ee551c0208279065e20fc25d848080bb090c2b881d70806072202dc0c300120a3c04984e72556135449691f90592299c38f82e90aca092c0c283bd0f421bdc386879111ee226c478887705ba0b643558a3d07421c7476b805d0966016c9a9849d26b6551c5798041123a200c1a2831d065e2a5c80c8a9880b7155c3f2805a89673a8c7868def1da23d840c7881280b712a473e8dc91cae3a0471b8e29096600ec02d44a984f603f40698e028853372471b818f1c51024e14780c300121aac38691f92556024c1c7905b04aa252416495670543544409fc4d709fd024e06180090d560a3c3868a3d255604fc20480930dba500483d821384261dfc3918721060a51740668dd6842741eca00877f0e861d0418291811bae5172049c7ed051e030c00491f9027e0b7416482d908121bdc355870d147a0e8496e8093075a0ecc51195110bda17bc3b287a322e21e943d485b304861e2c47b88ef113621b410982179eb63e7c7108eff1f96244c7f84213832e27fc1098acb042e09ec43d41979eaa3d4c7a18f472366379a049c0c300124b7414791f9027e0b7416482d908121bdc355870d147a4aac3c483a102a6228426b84e9079a25cc3cf8ad5030a299c01982e90496492c0e78197081e488c3c888f111ee23bc47c8877113621b440e81d7041e090c27e87b70125075e9ad81bd14f229ec80c8a7c812710a49ad8acb207a024c7518f0d03ae39420cbc78901860024147870d027e1aac51e91f905b20b2416e92dd02a64aac4b985f08127024c714804104f220f441f90f50fd2065c0c784a91c69065e6df81970542371a254c18f108a38ca049c32104f6218404984a895ab030c00492ab051e1e2438686ab147a47e409f82d905920b7496e815312e6174c2f84acb90c21cbc5ce486196622184597442988522bfa13dc03f04f512a65e98bdb2a1e2f9213dc32104f621043fa809b0abe3084609900f17f1054e20480c320f6061425487c50a72054c1de87a1054e13f43d88e790e410a9e88682a68a731f143b1875d100e12fc1f0854f1cf2032c8b344a98b66090c9ad8af309ca20e43bd8803123a3adc7aa8e1b03b214e209fc0c300121aac147870d255604fc3bf83bf08220f642f6931a8823014435592ab280241ec4bd88f4877f1dfc1dd83bf0ec61e7c3708807077236aa09fc28f01860024355870d255612a445084d707760edc27f8145027e17b42f7879f0eca104435988a3883613f627e80cb258d106e3d8841a88230614274800925ba1c341218411016e141403e82df0132405c2fa8f650f6651d454c441180121c342d9818509ae1aac51e81c915aa228c3d9841108ed228e00492dd0916460480b860111462b2a245c54f1cf2122a56ac00909421ec43919017000912a614780c300121c34a00907b09520eec028873f12622b261828743244512a60618009051e1c34a0088db20f64b7435587630eba23d4028804709520b7c0e48189296a40d46e781a908ee18040de8a78899f133c0674abf8d9e3e2a2b2c1c50aca) (ReplayFast.packedGroup 6 0x2ca71401f88120b5400f844705b227ac7c382fb02a60b5400f8447077a02541f083930ec20b647c382f70dc60f1c16e89350186102412183f50816002c34085b3147a47a44d380b7030a049423b935b0dbe09ac572409585aa007c16c83c707ea1024205800b018624d413d401f838a102400f83ad012a37a409f82d503e2051c2c5815283e3102416a81c5012a37a416483ad0eb2559c0a9c70d0541025604a8152828f4b8c0a3827e812b0fd40e2877f14463b04061840b001604fc00f82dd05920b6416a84090e1a02542a491710f4616cc0f882430f52358c02d8817042e1b7c23d8196838b0b544a4801f077a1d740a9413f85aa07144a48409027e0c5e36583138e1a540209fc1c5071e007c16a894908720c0c6f4813e85ff342c5948d4719a236944ea8db4853f0c1484280c9019a1d0c32987c0838b07140a9427b8cb2171a0a9c01f05aa1c343558a3d02a6084e1d68c8282a74b7435582d50e1a4aac16e82c905b20fd4204840b077a0f340a983910726084a13cc70d14ce5404a0084bf159108864ba893f13fa275c50991fd14a90716061800b07ea102c20482d5003e1d741de811d01ff01445f88be315422f5c59f91fd1831025638685ef2a21007e4dc81c5012a10fc3cf801d003e1eec054d0850be9007e0e2809500360fd421f80c308160b5416c82c905ba1e7c3d083b301fe1b8400f801d07561d0c289830504421d7c2e787270c5a459c05b80a90e16054a110c76525f21f420e2c09505aa10fc00e87590186002c1fa840b08120b643d0801b0f3e03fc0e28723060a02e4054870b044107163ad87b103e218dc05480b7039103fe00f801d01fe07143dc87bb122e421439241c58d5602aa07fc01f0eb2106c05592710e4609ec3df40ab803e00743a18741060a295a04ac27907661e8404a924907560b54055409584f210fc3cf83f5018602543dc87bb041611dc066835d0e461c9435b854e812b0fd43cf843f04f20eac2048741012a03fc44b854f033a1aac403419d8bb2181c89487bc81ff20246e587bc812b1d043cf843f04f208141d983ab012a225c2a780ff0e4e1d7c08d81c481ff02543a1843f04f20eac16a8ca10b9a02ae38691c0812b0fd43cf843f04f2081405582d905aa1024205800b0186067440f80ff012908160e68203040a1ef20cec43f07ea1d0c182802d039e0ecc3d082d50812102c00580c30e1a06743db847703fa282c14f419d812a083c0ce42798e1609e2178c7a10f3e202c31b41f18efe1d6c3d886370c6a06d493481f084f742141ae8477006214da13cc0ab04430fd43bf87590eb60ecc21f87a105ba0b2416c82d5081615242f8815283e31dfc6ea881f044203fe07f81f084d72b642268acc844303fc5f1812b17ad03fe07f8e2c83e3296c550419d979219644e24095812a2fc45f18bd7167e187460c40959af22f246d780ff012a342a028c72f1af1002e0058287148201420c9c03312f60424307414b8a9a07c2068c98d0e4e1c8c00f8c5c80a3002c06194cd00122544223828723f21aac028897d09c613542738937125a496c16c88790ade15a40a58bd880a3002c14380c3299a00248fc86f70d561a0451e8951088e0344028819320b60edc36c87630eba0e441c988db0e7e24c417492230e82066c50a81f1033a19e4305419d8fda06720f8cb030cea1e743de88850c7906763c580d591e222a406a419b888e0a1c47588788327030c00594cd00120a1c8fc868112a2102416c8f8705f60a820a5d2230f4a1e8a068c00b050e030ca66800923f21a0426487df05b20b7406840e389ca2bca06ac9bf149a294a068c009126a41ec2238879248a1d743b186ab147a23848f480b70302517449a800923f21bdc9ad8b0d0f4e2c4a005d151051e002c1fa922f000e034406a905b071a1e0422880e30276135402884e309b6208c3d080f9002626144aa40138f021d942ef8013256a530c01940f9851e0fd4917813b10461e84a7282ab006641642d88dea81c70a3c1fa922f0f02138c42186bb1fbd035661180d1851e002c1fa922f071a416c06192ab0d56024c27184d50f02026e028876517b251c42b282ab219e0fb413585df06fe0bc407c914a81270e3414783f5245e1c3435587811905002e14780c300124aac8fc86ab01261354273892d001610fc82d89490592559c019810b28e210d43d987a9080a1c82033ce4d1cce372472b8e37122639da031c5570e42158c01f805b01fa3dfc7b08def1072018c7ba405b9f96380c7e2891d1f0647941a7403f9d12399c6e48e831cfa46cc72b400b81860024955809309aa139c496828f0d561c3451e91f90742016c204893706da1e7c09d856500ce555c98d83b9159e002c03c819d05961834533867905fe033a005c00909ce4aac2b2824b0aae1aac3868a3d23f21c3c0a5901705520b142fa91810ac615a4005819b02ee03ec9bf400b8be6062c30681b113160344005803f1c9e038c6f7403f81aa20f4420883f224a1fd43f4926b03260c5c01f809a832739946e18e6300762112005cf6301aa20f441f880d0fd2002c07e91a31bf1002e71d800b1c5d052e3bf8a6705be0bfc282814b0c0e459a071d1e5006e468c3f387e9101a1fcc04d8e2d0626002c78440d584f209d401d8dbc80cf030c004809309ce4aac02d84d5125a0db409d85650496)))) (q (q (ReplayFast.packedGroup 6 0x1aac271844929da4f8c3f6878b11e222ec43b83ad09ba16cc51e84d7075614cc07c8af72a361e9400290170be90eb61b6800b00121aac2718789089253b43c888f1117621dc43291f909ba0b7416483ef082a16cc51e92dd09ae0eac29980f90b9e19049258af72a3627d408e81a70f4a1ea4033805b063e381a07cc009190a0ba407c43ab8f2223c443b800923020ba41428215203230da1c9d1f508460e461c58c30871f33a46818cf71a0e404467040f9850a03e410a872f20322f9a1c6ca4926290dfe3e68b1a86db1bdc8fc812086cf17d49118305019a36aa142c28517c105ee3c0817a86c30bec3ec434f8d560a9a0cec7810a4606741f84335853e0c2a197c781019211d41a34317a5560a320bdc47502f60fc2180c0b727c10bfe92993070e490bc6810919d0c1d0b5e2c485870f7d0ae60578fe683373bec3e38a592a36418c0cd89b50efa1d22159cb1d286a2c4a149c6b10de90a3e237830106cd0a363a18741019d0a1e6b4872f18190a163978ce884f716cc7ed4275a54e1a42135c7c708ca542a12ac2e9044314cc8c0421597aa1cbc65541d783ae2e7c2e48ba083e31bfc46241d78b8617045d6412b843e04aa0c4d11f031219d431e41c78ec214e20e2c05f151a053a0cdc7c7091a418c82287be82a718fc33292868297017483e88ff175905162a3925482830bc42fa413b8f8e0324065846713b504d60288c26824b1cbc57f40f99ae235b480a8d6a81870d54946400b851e290427c800a802724ac825400b802610fc411800a803f175498d400b802610fc6f4801f051e095426d84e301f2002c3bf89291085002e09a8013051e416c12a843f071e007c6f480f92af6138c26d800b01860e8414281250d96143c09d81412732190c0a9833f014229bc4ab82150f5e18da0a0c141170a2b9464c8d351a8234bc7558d3a82830c3c121811d0aae365c9d485e5115e222c4ae8f3f04ea050442080a1008a1fd472688cf1bcd050653791ff086904ee12a84e3087e0a14147865e826b004c00f843f1bd203e42718255071e1aac2738a6f17b210d43d487b30f46159c91140f9851e224c1de40c78cea070ca35409b8eba1bec0f881bc8027052c009801f026a007c22384e30525004e11080130136539479980c70276539415583f7071a007c39f80f90d5a5092063c38d06d9026e0098221003e030c063814101360884063801f0026052c005813b0282047439a80c303361dfc0a287630ec20ebc2034145851e002c06183b70f4237ac4aa931b0b7e365c19a826a818f0714110409b8c861ad496586e1126d004e11081d707ee052c00f82870c861ad40e3827b028a04ec1fb8781071a007c061828f018e37ac4aa809b08a2004a143c1d70f02088413d813b028a002c1c682a70d56309213dc1d7071a0db4110426b9792342c32c8cd12ac236ba0ebc2210186052c00f800b051e071409d826b184a190c355854703ae498a135c01f09c6002c0618bc91b4a342c32c8d9719a236bc83e81b90a51071600f836d07220e4c26a84e703890886110814b0f02007c005827b18490886061801f0016138c110826a84f70a3c27186ab255613542738bd9050e0eea135c27b04d50a1e273892c84f7007c14784e30296002c0618a9104f509e61b4935e84d7002c06182fe8297052c00f84e308120fd400580c30443269c15c819b8c8e31120a5c40901860fd4005814b05fd054e32184db05ae0b641f7851f0ebe158c81d86348297007c20484e307ea002c061864704f61f140a7866500be1d6c96381f90c6d03fea2f958281a3340c69f844d1991024e6818d3f296e332200fc093003e0a3c82d40959b02364c27b8d528127030c0498095299a269c068801f012a03fc223828d02a503fe264811d24b6111c14394cd0016030c81f89c304420f62068c095299a111c00f925b0ec20a1c068901705ee024c4a8801f24b61d843b182870efe1c340cd8a3d06f207cc30540959846024c00f80950efe030c147870d0d5610441df409581261aac95586dc8127007c81f8095003e40fc06180ff04d605140058093003e496c3b08391027605044a88033088653341438447131a405c174875d0ec6066c50a814b1a8e002c6d78cd11a16365c47f92252031024e04980ff0186031c07f826b027605140a0828f0d560acca0084c111b623d43ae827886271f14359426b803e1324611809304d507c65a381f084d709ac00f84c901fe030c147870d0d5647e41b6940120f61d8c3ae89e906fe141416d80f5116909ae13580fe85431c9c3908743251909ae95588a106d9054e223829281ff03fc00584f929c503fe07f815304d60ec418b426b82a603fc1c6831307c2007c264800b018613e496e826b00a20a82189c01f099203fc1c8875d053e518a0a9c0ff02a624bc4504153803e40fc07f838d0722002c0618313023a0ec41108152862703fc1c8875d003e132414f84d7190903fe07f801f0016030c27c828f01262a4417f42b3851e0c4a07fc2b3003e496c08e80c3001613e404980fe8567007c91f426b84d62b920f8d045028d007e005840b29c607c4143801f23f10a5e15b8361052d0a865eb88c1183d09fe3d884fa83e3102c005801f051e07c2135cbf1170a348c1598d2e83e347e460041c5937200ca0a3d16703fa1ef209fc18526b5007e00f840b012b) (ReplayFast.packedGroup 6 0x136c27186ab05f60d840708338812706a488f8fb3094101c62ec831a806b0024075805d0d0200d202ecff7009a545201ac00923f21c0403880090d56024ca00800b20f60e7c00f80d101d647e48c0924f06720cf43cf86b305b21cfc01a88db061e1c3c02e8f6f1f1603561a4885681a30ba4049831300bb1e24038800923f21fb40059303012603ac18786ab25560db43c888f111ee21dc454889b01aa01341c78393036a03445a2805c81a303ac00486ab06da06f4096820f2a6a19344d285bd01a104b63a881bd07de0cfc3cf87a11aee051a06ad40120f60e7c98186831262217c34481890f6218f40e481f9016e3c548f48139082a04fc73786c31d6207647a7409381d60024a3182fd001203ac3408092814b3dbc7c58fdb0fde3822049c00923f2002c075946305f60ba403886ab06da4c0c83d8093039e0e7c3bf931b004a47042df804d0f220cfc47888fb06d20b64454888b0bc60174712820f090634b2049c2e901aa1e42038c00923f21c04052800901d61aac2748ff704fe152c26b91f9255601c41628f8f142a19d425081c3040600cc09682fb0eba3b0c19e407186da002c00480eb014a05042748ff714421fb43c588f1111a09fc29984dd00e217d419c87310122024c5c88b9d24822efa049c7ed0f1623dc44d838f11f2233447788b111e2223443b88290766193425081b503ba024c1b3867f0ac1024e2bc809287670ecc6b78d21283615821d9cdb11b3a356c2bf874b0da50d9e47b889b11e220a41b34071801203ac05281410d5613a47fb84dd0b6628f413f84d7202e01c4002800901d6135c95582fb001602943c4841507231b9c925436783ba47bc33f83b284ff19042e786ab12b609fc31d918515ed05062e784e923f24aac22a83e10cca28ac27d81410a9637541b38339058a28540e18a6686cf3e2407394e6814b00248fc870100121aac26e8a3d01d613a426b92ab190a0bec01988bf014a0c6e3bf8976814b03ac00484e91fee135c64282e906da1e444788877001613741b388f711360e44075800909ae32141b6879111e221dc47b889b11f6222c1b384dd014a0ef480b82df122a0cfc3cf85b323f2112c2458f6f1cde3f6c7eb855b06350ef6075800909d23fdc174800b09ba0db41b48325077a11f41c7918b189902961b380090d56137451e80eb09d2135c9558c8505f600cc45f800b0f1210541f780a50efe249a052c00901d6135c64282fb25561e2400584150dce13742d984e91fee0ba41b6879111e221dc47d888b11ee226c45f82f70be21e8419f80a501ce02dc05d830108ee07346d583bd1fd63d447968fef0c36369a1dec0eb001213a47fb84dd00160db41c783bf072610641de4391871e10748c58390877f2e0c5af8ef3071d0ef61c78423037233147798d388767343468c900f1a390d9e075800909d2135c642800b202e4aac17d88bf23f21e243e28645155a53b420a832505be14bc38b813881d700248fc870101d5071e3c1895281f30eec6b540eb838e03ac3ae87630016002435592ab06da03e426a84e7123e201c2a3879111e221dc45483af06ce34b21d7c5eb11fe3eb45dc93bb18e90d9e65c8c65175233c49c1907481f30ebc0e380090d5628f4075836d0f2223c445480f907c229741b343b187622ffa07cc28711fe03e20e3c00901d61d8c27492ab09ae247c26e84e306da071c1db86410f2223c447c882910ee23341428215076635c45ce8d212706058a1dbc7630eba1aac4038c850a9e033465043af8e1a0022147c6ab25561f1432294ed0d660ebc22441e98b12055207ccd6d0e5e305a075c0090d560a3c27384d503d203e4955800b06da1e44478886510ee22a41db931b0b7e17642f18033049603ac98c956705d232e4696901919e103ae2ab91f905920b1407583b99ede39bc07e8fbc876f0edc2f1907d0eaa31b430c8bb0876f1fb46068cb918ca2ea46968d8d08a64e02147c1e901f20024355836d051e1c341b3c36d0fda1e2c47888a9076e35ac83e8d68851f4c6c2df879103eb23c445483c683d303e400491f90d564aac005836d0f1207a40fa957b09b6191c2248a3d0f2223c44c388a9051e3f5452682f19b2235fc27b8d50851f191c3e286ab255610541f782c9148a0a3c4958a610d2a127411c898b002503ae35587db01d615a416f9017230107a6004870d0016002407c836725ba1f1433e91f90d560db4a0093030d66236c1de879111e223ec454888b12820bc47b78e6f1f163ac418d824d05be03f4a5a903508fa120c5ac81e885e31e4447888a90f8a1acc00486ab25561e2420a83bf0efe4c6c87e91ad0cd20ee42df847115820bc42f181bd17290ef600486ab0f220ef4478931b115216fc1e3c5e3050d0efe6b48d6b173a422462d43bd8f2223c445483bb850e1cbc38843678892115438680ab8d56500483d83670e8602ac182873e86370b2c16d8f8b1f7a093407e40f980121aac26e8a3d09c64b74005836d27c61fb407c878b11e221941db8b9d17fe352c6908cab1ae2316c6b98d6b27022d3427b831b1cf90ede1b6878b11f223341d9c72f07632cf460e8bef16222fe213fc27f244503e607c800909d2135c26e86ab09c64aac3e286450d660ebe6428303117e2abc451876487572f3c59e83ab17a90eb610a872f179e2cf41d5ce39153d03e61b6800b0012)) (q (ReplayFast.packedGroup 6 0x9341a1885d06dd03ee06c80350072424448a8377267e17ec80b82df081a1114005836d06fe08744e9878b11e2219445480fb21420e948be8cb881f731944a38c7481b300d401c9091122a0ddc99f85fb202e0b8438582df00160db452c8125081a03ec06c8790828f2f1c68494f3164903662068377267e17ec22290670f8e19041aa80d90bf6419c32083550f8e23dc44d88f110ee0ba41bb933f088a212c18686af133a4f8c074838f0956112c8c54125806a00e4848891506ee4cfc2fd901705c2296438582df081a0ba4044800b06da1aac17e82fb09d2135c0738033117e03ec51e879111ee226c4788877088a1f1c255831b0896462c1c740fb969e316c63c8c55156a1e442cf821b0cb5036622e834709561dfc0cd40938f9a103411d807b0126437439987a11489024e4dc89388073308c049800b006a1aac01c870d01b2500483d80fb0efe19c400f93d5073d03ee01a864b01f31f1c97b80aa81b300e4386803501b219043e388510ce226c206cc03909ae13a42e686ab25561dfc9f18265076d024e00580350e1a00e41ee907b28021aaca2880ab073e007a01cc70d006a00e4049940120f6036407c885f008e1c3435591f90e0228f42d9940111b61fb496e803500160db43c58005081a0fbc07d803f063e016a07cc035012647e438087ed00160db43c58147025a02c407d87ed0f1623c445480f90776085462d8287140204920a3c74301261c3401a803923f21c04a0088db01b241ec0059303073e0c145338047028e103405881b2828f47e438087ed06da1e2c38685b320f6002c98192dd030a03ec7b282d91fb6538407140fb91e221941d540d98f8e1aca049c039006a4b74386800b028e16cc04940b184620622049c7c72a3613a4355870d23f21c0451e80930bea405c058840d000902c621e86410b9e11e492589f50292001408583ef05ba121424c81e500b600fc4808217032e02040588fed1e7222747bc40938f8e546c21e827f0a96173c27491f90d561c7c06c80fb029607040e181a90126447c08992a50941070e32085cf13ea06c20e0c2db00f2277c252414b8c82492c0a4814b28e103ee3a186410d564aac20683ef05ba492c07d8149132a052e3d8883081b31c3c23c8499093603640a54189846e0c5a0a5d4911f523dbc7de824f10a5051e01a87c72a3610f450e4039806a1f1c3868039015641ec97b864b025a3bec34581cb26cd04b622e843d0f8e1aac9ed83ef095500e601a87c7025a53b427484d723f21c04a3187ed2556002c1b6878b11e221940a38303123e11740198435091606d40e09223062e0df440d84ab041e00e41d68b9c80731fb43c588f110ca23e4466882903b60eb401c82b30246316a0a3c0350f8e04b43d185ef28c653b41aa870d23f21c043f692dd00160db4182802d039e052c3a88146829710343f6878b11ee226c478886501d60eac1d6821518b632fc09241478f1623dc44d80ea825b00d421e91f90e02518c80b87ed25ba1c34005836d0f1623dc44d812d028e0d54182802d039e052c95b80eb95d62efc075859f1739052e23c849b05be417c3a88902828f1e8427484d70f8e1c348fc92ab027e1194249849505be1a7c29787290c6104fea3187c70916488c3a0813f094a0df447e85b729f904fe11a823d062d04b621e84e909ae518c3e392dd081a0b7424284990916488c3a18305005a05240e7818526b606f454740eb97622f148078b908073329c62b8cbf15f500d600486ab006a136c5208a3d09aa03ac27392ab0136034401c877f004a32243ec836105ee00cc0f985d90c2a0376089931a81a3110417e87d88137151c931936f05f600cc34191eb2442045c9524063829a2d6201cc039001229043f6836d0f1623c4454800b0d5600d426d8a3d09c604fc7ea4039801229043f6836d0f161aac01a84db147a135407584e723f24aac0058789082a0fbc16482dd03160344019809b00c6322419f85690ade488c3d183170f4a1eb40f194711fd63fa47c88e111f823acc043857b0072332a031c789001610540c5800923f20b7416486ab07de23c4454803509b6290451e84e301d6038419c82e905ee03740a580630ac6100c9118477039a1ffc96640638aae0c3ca60806301db00fc0578def049a37d206ec03500121aac27180eb09b603843d0879f23f20b741f78789001610549558a4506720bdc49584770259026e00486ab01d600d427384d525560fbc06880330f12002c20a818b23f20b741648a410fda0db43c588f1115220a426d8a3d09c60c3c04d8c890fb20cfc174809101da15a42b7814b24461e8c18b87a50f56078c0b794711e2a083c0ee81e101ba24747e38f831ed21fbc70140dd81060d1406e8e151c36376470e80e5096d03761a280dd007243c42be8ff304223e7204dc44b00121aac075803509ce135495583ef01a200cc3c4800b082a062c8fc82dd059229043f6836d0f1623c445484db09c6155c187879f0f42038419c82e9028e052c04d8a23034e019c0578def1bea093407e8e02815f3d748d1409b813602bc16b840322a60af2057c571298215043dd87bf0eb602bca4e867a828f002400586ab07de03ac01a84e309b6038419c82f70f421e7c22592ab0f1210548fc82dd025a0506522892a827f0ebc178412d86720bdc2b894c10a821efc33784ce81a3) (q (ReplayFast.packedGroup 6 0x151c40343e18f3a50721eccdb50b6a358a1ebd2a7131909f61ca846d23ed04de13e8136827f1f34a528463158e1fec553813f019d0f362318ac70ff6253c03041ddaa62118c56387c71bf6253c0ee80ce878f08dc55243bf8a0649ea092c39502490ef62ec93d8877716bc04f837909b10ede3c38179204a49f21d9c92b019e285404f84d88763191ca6f85a3019d0ebe0468592875b1ae41b043ab9c1a02bc73843938ce653ba1c7c28d1e5d028622082fd2a2a028404f82e10112247c4a2843311ae0a342a08724820f041c5bd416782ce08ba1c6c64725dd0dfe3e6843d204d0bb66068197167909262a3937105da1d7c124436f805e072a1b5c38513750d3e3e2834e86cf009422443558f8a1e044b680b9069f1fec3c0828d0f721164336846a85271e0439d842f05621c14149434988de1efa09fc4630f02252c18f8e7f07f21d0c156813f14310c7e1fc82b12aee51bc8dc431b86fa0dd471f80ce862b1f14a7e43138b9e1512133c26707ad05ee1cc817a8603163c26642e38f420daa170c6b705c50b1e5ba8f4e857b1f34251401182e20042070c6ab01c10ace2968b5a85371aa4389425188624df2124c251049109863208a1b2495077611b84a482631cec098419fa17228e20c8c035267e00d44848c22828f1d64541895481d724c461640e38cee2852023c76b0ed2290a01ac0e3028e098412180eb18c21da4005851b18460db43c888f71136067c01a8781008e13a426e84d703ba28a414d892308da11044af9315071a467c8ce82c9058e064457f4261828e03ac6308c2306da1e4447b889b033e00d43c0804701c613a426e84d728b216cc14781dd1452248c159879f131a09843c083ff22b21eb400242b391f6222c47c88cd0ca234845908d7083bb1cac50b81dd201e357a147c46d0882257c42d414781d631843b4800b0a36308c1b6879111ee226c47888bb033e011c01a86450f8a482c147829b0e56051a14dc651282653cc57f428f98461f14322920b062a318426e828f1452135c27487fb0c8a1e042e28923155e19b41558a1507fe4f748ac82df00f22372147c72b142e19446af8d091b5a403c2e481b90ab2188a075c19f006a1e0402380e300160db495586ab09d2137426b89230eca2bdc45f946305d20c0c17d828f03360a143c888f111ee23e443b889b119a47d407583b10372073e3978d6c833f011c26e836d0f2223e44668035008e08441ee80e30016067c611851b18c2073c01287690ca235c46908aff043e048c5dd4211a5562d8c13f41cf8e56357c6d98ae128fd04961559566808f073c40a81cf1ad204940e7800b006a011c02e8d7f06da1e4447b889b11e221dc6c88ba918ca33c4108847f1b1a40443868d508423518c6c282e92539073e005836d039e0494023800b06da01743c888f110ca22a483e8c6d19ee54145d8412580160db40e78125008e00d4005836d00ba1e4447888a905360844024429b96c61aac95586710baa007c1cb890d147a4b92108c21d22da070a0f2c5eb11fe516c9758a86824b002c1b68125039f205428d81970ca104960238025006a002c1b692ab0d5601745b191a703ca3ebc3ec8361039e0ba448683ff0b661e4402488f9119a23c44548877075e36346a88125283251fc7578f2703a62ea20f2cb630d564aac0bc80250f0e0a6c1b0890d147a19a493d4047808e308a055c3ff1fbd011e005804706da1e4447888a904220a1a023c0e3006a002c0f2870d08da112423986ab2606500483d80ab060a0ffc39385f50e7e1eb402387a30c56223c0d741e58e1a038c0f280350f02062c96e86ab23f2002c51e9303280241ec2d983ff057a0acc3b188f5008e06cc5b68a0515150ace0c580350f020ffc8e09159008e0b1415942bd806a1e6c16282cb05673f6c7048fd51cde52c428c855f2351079638680e3001600d40f2846d0892115405541e5806a079401a907b072a1e0445b8133069d09fe27484d708bd0996261924b097e2c12118c5190fdd085e2e6923315ba524c58c814881c700d42c080e283c751bc8dc83e6834319c44a5413f87f21d643b08463121e0d1a071c0e3184503e61fd84a503424b42071c0f9006a1aac07184d7255613a449192f3027e0fe423187811cfe252c64283eb0602082421640f9806a1aac07184d7255613a4491878115ed038e355813f255600d407c80e3296a0df43c0899481f31c34325858101f1038e01a85810e1a41eca00803507f247e407182cb008e1cfc498885f06be0c1422d92d11d721292071d2dd0e1a04fc01a86ab1482078c00593030b6641ec1fc92ab05be0ab410b894b1d8a46e479994e11eca038c53a8eb6842f06cc0d7823707ca26520f1ca3d0baa19c4972413f806a078c23f84d70c8a13741fc8463027d084610e85ea83c71f3401a81e306ee0fe4222833f01ce12ba0f1c0350e1a0fe483d81e308c6079609980aa83c71f34a9f937d152608d441b41dda79a36ca024c8f1115201220edc00b0335070e67e88ff19e101260248c64833730ec5e74197825e4bb48c3878a831319c4a03414b825e4b0408341259aca339494e8b9481f7145c39d877d270a03146d540d9a93600ca01cd493160900d601a8479001600e418790910bf64cfc1bb8915202e0b7c170840d0e1603640a680fb0b6608746e88eb71d4a3aa475180df0076) (ReplayFast.packedGroup 6 0x80e10e81fb9d463adc75a8dd104623a920dbcaf5156e06c63648dd082ff15b42b4832d019602ec0668441088a00943d0830f082a002423b8bc902fe091405281ab24d2022c42a40a58f42469c0878b0320a6365c6d78d47190210cc6da4075851615b400b8047065a138c26d80e1019602ec0668441088a1e841d784d509ce1c240528139059601d40048477020209140bfc66d0d290406a3a8d4680eb248ca6280750f0212d2052d33f004a5164047c8d30901022e82e8c80808f1e8c2b7833e802f472400b80470116023c3d082d70ae1023e26d933f0f4615ac0f582c505b20a2c16d808e808f022c00b80a524460de416282d905160b6c1b8837706d21354005870909c61bdc26d933f0aae0c3c2868101142a23f40138089234e2bc45398089004e002402383e70f1a4bec47d818b116a222c13d820f09062822080d33f09b60a2c26a850d06f20b1416c82db020216ec047c30f011d0406337808b014a1efa045c0a506f20b1416c828b09aa136c99f81010a1a022c0fe820b090a16ec002408b8202005c052922306f20b641b883770516138c38486f7267e002c46e8a150116009c04487e3234e2bc43d084410ae237ac93c868d0f0226647bd82a71c4a0e044ba896b03ae48e44b34101814a0b1416c83770516135427384db267e1bbc080817f01960dc41bb847703d6482c2b582788203032c06080a5002e0de416282d905b60dc41bb84db267e06c423b81eb0202482c122856b0b2e19dc70c41b189ce13541bb86ef019603041bc837109c6002c1f184b5234e4164a62833105f2004c3468245036619dc8dc40a589b60a2c26a87f906f20b1416c82db267e0c3c052831723b2023a080c64722e20ccc00940a589b60a2c26a87f9002e0b1416c82db06e24cfc18780cb0e92460419287a30ad6023e46980a4802f0de416282d905160b6c1b8837709aa138c27384db267e002c1878533011e159c2b1856924a6482c3d18025064a080c22185410e460a341558101002e1d7453381b1223e07ec0848e2513c506c609585fd035e234c08e86010fb904ae0a6860129c2234c55e410185b64a2c8d888c7067602640d888d30255005e10282db036e1ef418a8209013206c400b86011576210c53c812b02022b145518ac308662ae2155c4751246475a101d33f0406163c2a142038ace482c26a82ab011e0dc41bb82030f7e479c2c686751429080e3ad87b50d1a032c10185548557023c1b8933f068e1ee42c6820b14290a7e1458c8684f709ec70780af1ce509ee6f980af1cd61b3c729427985b20b140024255aa0a218c45c911d112a09548fa4221843e222c417848304f2451a0eec82b105a422c44484a1075105d617482210c4505c600e884e806b160495583f9001600d414f817103c500d61fe86ab255602f41fc800b097207740f1878716c605d4155831f006a2e5c2eb827b100d0aae1fc92ab001607740f18787072e0aac23183e883bb077495580bd07f239fc1f580b107e9077695583f903b909ee25c92ab063e24cc1fe80bd07f205d401a84bf172d00d601a827a817b118ca5280bd25560f3205ec3f90016078c0468027011e02f40c194c70e4d12e621e8395226212e225bc77f24e512ce9118613229d12be3e682d70cda0af2254c70114ed128618e848289032e44240934f1ac612840c88d4b0e5e0a2c5fc44a1a69e358c2718d51032e4d3c6b184e3000e128465144a3a3b641aa250cd51025e4d3c83a8d62890b191c34c40d18d560bf4068936f00b911f643288a908f912060058c5488fb0e943aa93a6820311f479c877b1df2040475b447d8a321dec79a8eef1d6a0406080880521f111ee1e7841486a339e48168694869319143e286650b9e492c02f8a1d04561a5447184fb0cae12fc0398233019e4d94146834884bb0974ab7422586a2086c1128d3e84931814aa2415788820924355815705fa139c1708945123e48a4718902128cd110e26a844288d702e405b847688c30214962412b95da29fc09581b915a104ae55e8aef15b62b440958a7e88b7377c79385191e4910467358dc50a3239b2172d2670a221ee20f1c3f905ca1e0423181e312950b9620882e508ab13740a642e5882205341fc82b108aa001c27182e488ab04fc1fe83f909c609ee1ec827a88230fe4208821d1d61104609f841085cb0b9401a441187f21042228c79d2575111e27488be87af097c1eb42698f0e09a2221c6ab09ce026a21fca250ec910e626b8aae877b0e641de407580ea1354019429f8e1a2d8c2688b9682e31e0438686ab09c2136c1408933131e1a240b8876528c64f4c14f44358c86151c3e843e58d560f92219c12f128e426453244318e025342217d0d1179110a6271819088230fac3c0883508210fae563894b08c60fdc1f584288823104427182648853411410494c91215107638086a909aa533a18fc9c9110105d64a584630f0205d4380831e88331aac93144118d562bdc18984e91245102e26a84e71245102622093c0880f06e4301431faaee1bc4304831e84d30e64a6c41e9817615040f4826887eb39fc23183f5154a0a32202cb0f1b1e086c5d543eb92962b1c2318e7f208a0fac33d43f7958e19ec4a543f58cea252a09bc397026d0fb6331853f0fed0fae9e19472878f02ec2a085a902a905d615881751cfe118c1e3874487cb))))) (q (q (q (ReplayFast.packedGroup 6 0x3141b28a3e80df1f1c756406d927a12da033c4bf1042184a031c6172059015e9bc8190808b01140d2800b0291011e03680d3235500ee1458190804309b41b6401789aa2e5c48d40118dae2ba45c4812318a1000e005828b000640a43ac802100221e54271814d23f200ec10e8eba80230a2c0018021002e40a43ac87970516138c8fc84db267e0094a2c800b002200ee187812102fd00460128fff015600240088d6280430a2c001801709ce40a43b084e323f252fc26d933f00160c3c3d1902719121f8c023856b0ade246c6438021029a01f401d821d09223ac4a2c82c103f500ee005814d04860cac10e803b044a27fa01dce951d3a3a5c6e68ea10a3a1fba010c28b00061e8c2b791f9297e321c02383690fc6409c00b84e720521d6427184d50016155c18780210f2e0a3c6cb8d47190233445e491191b6900860c591f906da00241ff814705860eaa00bc44506ee011a008cdb909ee3692001c6bb09b60a2c99f84e709c6135400b83af008e111403a800301c20cb404f80110012248ca628033065e1e040678765055a11cc08a86a680230a2c001856d013e15a400b8047065a138c26d8075267e0094a2c870900422f246dc8441004a0ebc005830f1ac6004427b8fc51fea3dd47ea8ffb1f620d040728573049e0b741648e151006015c01d885704ee1c5441e9001224a43d4230896918c6438c22b86de80430a2c00b80470e122f2499f80030ada027c2b484e309b601d40129459088211143d083af00160c3c01082dd261a0b2c34f8101014a06b48d88365000900861458017008e1c245e480030ada15a42718441088a002c187802114c20292010c28b000615b427184db002e011c99f802528b21c24005802103162adc0d88d6280430a2c00b80470e124cfc001856d09c6136c012830f28b2002c0db81b30592022c0fd401180ce3602001c075002e1c24010800300220b74031406799f24eec637406380160a2c0238445082a0eec19c8441004a1e841d784d509ce018c11981a70346241406782f705e600cc03381cd0a76534c43e87bc80cf08cc033856302a5019e2b8868f0fed018e1dd828b0672011c3d084e300161a6453085630cca1104222802509be018c3d887b5244600245e480090cb24b32031c03f0412016e17781aa80234cfc14580170672000c80b8021008e1e8416f8011027240bc38b4011a67e0a2c00b8339004201d402387a1075e004402d806305ee46441d940638f7a0d740f3405b85160ce433283bb004a19bc01fc8dd085a194a008c02107764cfc14580170672000c80b82df00ea011c2208445075e135427384db0eb61d74008803f20be08cc82880cf05e60d7c01987bf023619940e6403f8672405c22087a1075e2914067835f0f7e19940e682c680231e8452288dc800700841458017008e00941458339267e136ca2c83af09aa138c273800b0aae0c3c00182dd05920ffcab68011043a38a413c8ea28023092c0198011007e39441268e56807f00fc1268def1da23a8c0c780ae807f37d441980ae8007155c1dc8e6f1ede3ef4001824d0d2e035c7c587f506b60b2c3f58e0900de234c3fd892a804301d4145933f09b6005c023802528b2138c0058557061e008401f83b91cde3dbc7de8003049a1a5c06b8f8b0fea0b2c3f58e0900de02bc469818b22a6018a01fc3c10516138c01284db088a0ce499f9459075e002c2ab830f05ba0b241ff956d048600fc2cc85bb080602e402d802d0496060a02dc44507fe090c271956d05ba1c24012844109aa139c37b8033061a0044221935b039a06f45e48a850caa2a2201fc28b00160c3c10140218e120a2c2718017008e009426d833900ea4cfca2c84450f420ebc26a84e70016155c18790170042092c019803f05ba10540c5805b0ae23754076405ba67e0a2c19c901709b61c242228441075e1bdc2ab830f0b76454c20180b908d60c3422181cd046206f40848067015e378c0ea8de6807f405c16f803f01e616ea01fd017055e15c2010d33f0516005c19c901709c6011c01284db28b21e840058557061e01e420185711baa00840a6818b007e0b741dc403f80b600fc07e80af1bdd00861458017008e136c20180b701924cfc19c90170e12138c012844528b211041d786f7001608b41228443046206f488f80211e2a04e420a812a848b1104222800b00120c345e4802d037a447c94b8f15082a0402116c28b002e0ce499f80470f42136c20185711baa0324220844503fe27ea03cd33f0516005c19c90170e12138c023802509b6111403a8441075e135427386f70aae0c3c116844305f60bdc33d81cd0066033c23b8079046206f48a9827a846300945e481d70fda1e2c47888a90bc62e8c1e58b9f0bfe2e8203cc00b021205340c5807905be2d0403380af1c0603f46f7422d888a002c187800902ff2f24116905280eb0a2c00b80470882111401287a1075e138c384800b061e033405d80cb00ea0ce40bf830d005a092c0e491a7046200245e482a7048a06f2153c0470882032c066844508ee1e841d7892b07da14f413dd4c10f7d08c61e080cb0176002c2ab8231048a0ee41ff8183830608748f08e2904f303f475442318196033449583ed20a905fe2a09169244501d6145933f09b6005c023802528b2138c384800b061e03842b6807505ba0b240bf83ff2ada) (ReplayFast.packedGroup 6 0x1f8a026c0e9011a0304573958d009a0de4060877f004a1734073817701b22b743ce84ed03e6212406740e78efe173430780e38cf2038a06cc77f004a05dc0b9803301b207cc06785070c15036623782f5042d0136074804d011a082c06080e702e60362105c04d011a0304073877f09ba173430884bd123e254c9d7834a81cf00947e440898efe00943e3940708ba19c433c867727ce13b41b981f3046e058a026c08901d20234060804d0efe1374073802f0536254a073c0890182013406cc4d7006503063bf85cd27a10236074877f004a1734046801d09c60f5a046c17d011a082c0448ae701821dfc0058c9d009a039c37380d8811b1dfc00585cd011a4a9c13a879d193a0baa105c28b15e101ce019807312aa5092074c20b07ba0ddc10881631df60904074900a842f25141b784368423082c3e3877f0b9a09d42fd420b87ba05f426e84e30326090c10185b307b23d3207ac0310d720bec07a417d89ba13a4012828b0fc605f497986ad0b9a4ebc248845e82fb0e640be808904fd05f61cb83950422009414f41118746075207ac72310e61c9a078d30d01e201f2059c17d0036009c01680b30a4e1dc2059c0b318e23c442ec817d09b606443c3860f16c603d42fc866904864d6c25340f581660ef43c385d902fa183c08881a109bd02ce07a80b3001611520c9c223109903d607a819302fa0e643c394d68327006c013802f0f0e00b40c987b7278e124207ac0b3001605342f78a41042d02ce63883ff073205f491d8269005e006c4d1802d004e1e1c48381930b221f5c059820b141e033c07a82e6827b04f49559141255637ac3d0898505161f8a09ec2590e0e136c35586bd02790966a3d8932840f1d8c518406d81761dfc117806d0e8607ca06ec77f0f8e17540d0867100aa3d9c52e93d50f7a52ac10385010a062bf495081810aa21c6c06e42558f061fc2127c525231909360ff8e4682e31ac43f885cd264e25c43248add02e251c448f839e848b1d8c08990b9048a51720a1c5cd0c22050c3074245a90e060211fc11312c108c6a2c851e845b1e0451f4225891a08fa110cb0d1b0a32e444f8d7e84131734ab440c181122b9c48a40bb817603043a0806c8407002c20a40218eda422c479938100421e3204bc65d2141011e9558096806f00dc02341fb89b610720f3c647078d049635c812483a3003c0e841e18c860e4a0eac0491901027e104809e83a71cf498f41c587b6137a0cec763033906de245855283631d6420d41ab8bae09620d3c515138d069609785c303724cec2cd91ae831f0fec7ef418d8a663b4c431417f844222ba0a7d0f3246504f60c894e281ef09b421440038516000c0c840eb832e3632064c80f1bd901be39d877d00de032204dc6b5013503863bf8ece818b42e444b409781c2034203ac6410b9a00bc14d813d02e601d43ae8661120d01d6017811b0eca463c0e6860d01964182039c8a1073d003e5b4800e80bf2f5c5e88c0f02962cfa022cb9705bd003e02f800f038a003c005863f0cca20c402289990f8a09cc0a7875b0c6a28ac03986950456069c07b846f0f7e01d4146937f0d8e281c16f400f88fe003a03ac0f50cca1f1431f8a3f0f7e1d6c1ac86350b1e025a007c00f0cca1f1431f80750c7218d40fc875b0f7a459c2138b1a80eb003c33287c500ea1f0c06287bf0eb607f451592650bea0024075823902fe0ec4a71417f80161f14066846f239a00bc2a8817f2af503ae3328075001e1f143df81fd01d603bc11f40eb801e19943e280750f7e03143ad8a2b0f86002c20a92650bea002487e926929c22ca203ac6650f8a18fc2c780750456025e4cc866504c625a40c68a2a80eb37542c787c500ea1d0c1b2875b0eba28ac04b8799239a00bc0018550812f163c03a86650e861d741b18dd50f8a18fc04b85510d2a266443f802f1265025e005800f0cca18fcabd844926d22664332863f09ce03ac14093dc801f19943e2863f0d2a063c332805f0c7e025c11a87f70f8a266449d87bf047a033c3a18a3f0eb628ac8e6802f0aa2006c8e7835926fe252c4cd823b014a16b4725807d001d068e37c8480831f199404b863f0196063ca7385830fed063e3e280cb0cca025c31f87f70b1e12543df4183a55207820bfc0030891058e3e3933082a727e450184aa828f358427b8da2802300445a584f7155504ce02986c0825706e412a412786420e9a084c633204103263e3873b04d601943be80c882030a2c06840ed89b60642024c10101ae0122070c6ab26e20a0c14a90810a9a00ca06bc0d70212064206bc10101ae3194aab80e081af035c0048c7d0c86419c61c40d7824231f43218b4f187203b463c80d70f02419c0698c4c81db31f40908791187223ec445864325de313409980ed23fd0426145819a8203138c0cd80f389c600ea076c4e318ca2d3c06b89af041e087c63c8647130e274c63685c10f1e23c445488bb217e074c02f8699128631d206bc4e318ca035c070c7e118d9035e3ce87c70f8a31e40248b4f189a1754aab812100121e4447888f9105223340b18faf0439012606b800700921e4206bcc7518ca500c61840d3843e27c43c8844b062223e2064c6a91dea17dc6f88f3319424a347658605024d02e63b483c30da902ae90381ac814b52ac6e594290c6d027e3038e2280f31494a2c40758cca)) (q (ReplayFast.packedGroup 6 0x23b2040c7b10e4101fe9a6821480db01b43df4071842a3cac0cd406da446189c3d1406786d6044202ecf190751013e005875b0bba173c3de91a7013e06b2026c61f1195009e246824280330ed40a684dd05a61af416a84e30032013c0a4907328e2009c2d9828b009a017428f86e520ae1c84611405d89ba1202026c4e309ba16cc1188480804f1af49f14019876a0534322804f02921af4a3880191c96013200cc04f076a052435e814d2926138ca38864500321e04013820325de308a026c7810405012e0ea89d325d100ee3e2864715be1d642d485630d321ec439087c50efe1dd434c866f0f02287c005814d26b62ca418d8008804301c401d88f100ea2744038803b11e20084531876d0f1a01b40d1868109b601344c1402180e2019c01d88f10eda1e3437b886f00da002c295804905324fec2258021026220ac152403b8076002c4d6403b8076012c03f855710ee3bb42f080a08077012c43b8eed00e22774397803b12fd012e043808500e20644432826d270201740258071000e1afc0408e86810f138c03f408580da219403f808381a209b41d1838109c6011e023935080ff28dc00580831052020406c406d80e2019c23c80090106021405d88f110ee01b4225846d084227ca036c06d14c602ec47888d910ee20a4005807100ce11e40048087011a01fc39884590f8a0a92043c0bb11e220a4005806714d61cb40708983088253b4152407f810e0214060406d817623c4036807100ce11e4004809d00fe0e545fd80cd01ce038c1ca878127821ce4948879f07e2067401691b92a71039e038806708f200241ca8bfb0b7e22ec041808701ce19343178625149d039e038806708f20024414822d054a019a071c395277e10ec3cf87372a7101fe038812100ce11e40048087010a01fc5fd93c714821c04148828106523ed408284f2819b2fec3548781019a1d1c15a86ed23aa1f0437f824880ff01fc380884680ff01c4033847900120e64090807f010e021407183d114821c045cb8e5d098a3ed2071c07102420214071409d80e2019c23c80090f02002c0908789010a11b4239809d17f648b423d80e38e023eaa04ec0e700e201fc621842880db02ec4788877001601c40338479001201fc036846d011a038c5fd80e70852174c2e882890139039e2df807100ce11e4004846d089622a443b8083010a178c21089e081c701c40338479001201b404283cf08563ea2036c07100ce11e4004806d0e020ffc37840e18106020451b80d981b226b204ec72d130501b6038806d00ce11e4004878100fe021c071809d07a60f7c07086ff20ae3f5a071c07100ce11e400482b1053903864c78356813b01c4033847927160022036c0bb11e201c4033847900121e040bc809d072a11b47d380e100da19c4a9085a723bd01b645d8083010e01b452740e190b21734374409d80e2019c23c800902f202ec4788081010a02740be842909c652bc0258e5e813b01c4033847900121aa4070813d00fe1e040058081010a02742ea86712a424bc4284892302661b6c7b387fd0f3a0f3c2158635249e396a070c00b001e22dc1ee809c817701c4090879080cf01c405d89d10eda019c3c740c5887a1f1ca8d40bb80e201d4033c0671419027645d88770106021c04e80c51dda02ea062c8bb10ee2784776809c80cf002c47888651052019c0388083010226b406289d081b3480c4b740c5a70209b40c884e312de480c51b4067806a26b4535896f010602049018a3709c6019a060c6a30e3102ee44a89e6813b020c043809c8143277427189e0813b265c44a899e811b31f477689ee80eb001c3c840738c9e40542e4876f09ee4e82038d34f14e101b644a8a3680cf1cac513405d92f21cbc4de404d8e5e289a00cc0192829009e1a481b0804b0134036897100ea05f426e805d011a009401389eb0d621cec0f78033047e045c4e680710016477408680670efe05c430940719dea0bdc39d91dd004a1bac41d8165057e245c64481f280cf019c019406d804a013401389eb02fa0174046877f0b9a2884036807100e61b9a036c05d009a05f426e809c804f05f402e804d0efe002c01285cd00da288403986ab27c60e7c013804d09ba4f8c51e811301c6059204ec77f0016050c355824527c501ce12f83ac80e301d40be804d00ba1dfc26e80250b9a48cc8c483d7255601ca036c36900ea01b40be804d00ba02349a783dd0efe1374012873b1dea44ac4b891dd0d6207bc1748323064e00cc11f811728e20274033c3d500ce01c204ec203048603c46e78e2515ae29f41518a7880eb01340be805d0016007400d839f0b9a1aac98d406d809a0094833898900da0dec03a809d1f9101d60be804d00ba023401287c72a36466c03a8c84811b002c062407580ea0134012906713121f1c8cd951b01ea02ec2a78033244617343db871d0226038203ac04d004a419c4c487c7017639d46fd874306e612ac468900a80bb013417e80db07ba1dfc26e817d004a173402e86492336555c05082e104be014c4a282ff256a0f543d78b1705fa46749148437073a11c40c0405d8efe1734026805d04be01d432089cd1232312203ad465009901ce03a8072809b4d3c0be8025009a00243e3919b007501361ee800b02fa0094074808d011201344d98a5f1426275c4ba93e70706087c225886704da) (q (ReplayFast.packedGroup 6 0x1540c294ab0036028c0de81d70f1e033447840558efe01343be8549081a1d641f780af00aa1b0202bc7c70eb201341f784ab081a008495587810efe1d743ad8005016e07340c384e305c6046c057801680430134955875d1ee61dfc15c92230e82008400281b507e61e043be8767001604b42068efb011a391c3ff854900aa0db4214878b11e222a40f282211b19015616a851f090100869ed8ec500422562026c1210ece1e2c47888a90016308c271804c808b1ef42ca87ba808706c43df4037817a0d1a010c40d00423bec9ed4021881a253c762400d81ce066a002c7c7001600140d081891ece01543388afd0042064497c825d003d0016006870b000900a603380488033002c02140058052003437b87c7000a0064007800b000610343808045032216cc1688ec5006e014a022c005081a1f1c0018019001e002c3218deb25ee1ad40298781158e118c73f957d0a8603e4a37804480a71fb4027c78b11e222a4026c78927fe075402995270e5a2f1a014c7c7000a006400586ab0052064406b864320ce4dbc20c80a7006a0d7c0588875018a00b4206804f02a202aa014c6bf001b001400c802906da048435e804d0c86419c006936e809b00a41b686bd0242259400280190f8e000c026800d05421c8c2a6924d0162015a014c0050032002c0c780290d5647e4136809d001a4dbc0384057881a2e5c03d8a0e801b01bc35591f9001e01341508547001901363e3843d08ba01b4096400da3f21aac8e88305054216e4006909f249900a63e380030f8e00a421e845d25ee0d4c3148ee10f7e4744a194029800a006402681911002136c7be945900523ffc1858fb706322e1c5c684f71825014e3c493ff03aa549c59e404d8016063c13680438f1201dc0ea4005800a0a2c02180190f8e002c026805303421dfc7b38a5d00aa19c406e956b29562bf43fc83012499014e00c8057001605340218eb1000a09b400583f905aa3aec090806f00a5013602b8019009a1e84021800b029a00143e3818908ba44f41288eb31d620b3416982bb05224fac16a815301763a943498ebb089e3a340d38933078a161202bc019018d013600c800b043a002c8338043000a09b43e3804d0242001c03792f71106014e3f686f30335013600590670086001413690c30335010e0058019000a09b43e3864320ce427401092f7028a0484559804321862f2c95f8bcc8087002c02181212185001600c800b06da06443219067029a00148fc8ab31d7500160c88019001e008427387c7213a190c83380050eb6015c88d8053148e12243de862d009a23a202bc00b029a015a029c0190322190c3e3909d0016053497b86b509b6139c01080050eb6014c05280af091e3ac4063c00b0439014e00787c7092e121c4e087bd231a40ec04740058d76064400c84db0042139c005814d0c861f1c84e81e125fe014c3be8781014a001424b849b1382026475880111fa9001600c81910f8e4274321800f09b61aec01081e125fe014c0028781014a139c97b800b029a419c0578499148e187c0628f6514ea3ac2062c305061200b421a40af8016053425282dd00730b2401c40058f021df432187c725ee1194233848f0f6a1ecc31b86350392158c01682b70009014e0c8864329be006427387c725ee1ad484e800b029a419c3b283e51246099c02984890926107c8f58569037a3d945958b2d14ea41d2029c1910032003c26d80210c86537c27387c725ee1ad449180a520ce0f9413381e125fe42742ab800b0f7a19d48c291eb0ad2158c02980af1382023a057c14d094a3d941268a7529c238a40578dd080a7002c0a6849f09323d9453a885480730874aa34019885219043e392f700a60314320892f0b9e003c3c487c70016492c27184d70d7a02b43d18b03029200e41308019018e152c3d887b5129e17d4252861f20ed0316062810482170b4425241058c82419c2718c23062610a44978281072103fe0b7820d021606a207ac14d1d6101b6058806c81e30f3409f40e994ee0e7446a40e3859606ca070cd8d180630245fa84ad1809036607080d9072a1e1438082b10862131c99140d983f6036403a88f110ca0644136912f01c622a449240e7a25e0a12071c0e10d52135c38094ce81c34cfc149957881b3002c0fd933f0335035e273819080430624443401580420052059c0210fa9024601090e080af0fe400580e303c500de007803700ae099401b83f900f603a400591a701660364385810f021603fc31e4057823a4d041fc800b1fb60f64070800722da035a01bc00f26820fe4078805701ea02440c5851500f606bc88f80e71c121d4401b4057801e0fe402b807b036639bc11b91e880af0fe402b89151cdd015e9a083f9036608dc7ed8e6f00ae0f62078c00f26820fe407880f59fb60f6400381910d7e3f7a078c3f900f63f5c074d3590a61039e2ad8fda81c7248475840e18e9e340a06cc785117a0acc2688cb312ca13844918bfb000e1bfc3548777172e0454a3894e1035e2ca2066c8a90bc62ea201fc66d007d030688e88b9037205d48fa40a1814236bc383848081773bec0b140a1814235b439781910516305a050c4db0901027e3e28002813b1f1c001408d9df611743e384dd25ee136c325868b047a0c5c3df4087851603b2042c12908f900f67de8f4f1d6239bc1a1803d03b2) (ReplayFast.packedGroup 6 0x1a0403c85b307b250047fd88db0d9a3e6a01bc77529c500d63bf87751b49006e3ba877f1b4a1dd43c08cd10eea365c3ba8daf0eea004401b864f0706006c3bf8d9b0efa36e43b38035007600f43518147044d00f6327811914d246fa01dc7750eb21c2c8148c00806b1dd400880370c9e0e0c00d877f1b361df46dc87810ece00d438593b109a2236c3ab822703621b343628fa0806b1dd43be8db90efe152401a8d62806f1dd46da401b8eea00dc3bf8d9b00221df46dc87810ece136c01d8d531ac2006c35183830ead00ee3ba877f00221df46dc87811b7636d46688da51b5e1a8c1c18118806f1dd43be8db90efe136c2a48da51b5e12046da803589ee1d6432780730a6602047fe401b89b63292009c7590eb6498c3d892208023002c3ba81d4800b1f1c001800b0026006c0028011158e118c73f83f92afa51e4271878912c60752010c76527ba176401940198f8e409c323816b0cd246b42448b8a8023004c00d84e3001600d4090804f0ed22e1a002c01b000a00441368018802310a401b4005803600443e3846301b200140108346806f04840058053006b44d400c4005803600143e3832f07ed006e01a92ab0026004400287c7003610f422e883527aa1eec0e28f73073a00dc00b840d2176081a01bc01306fe117400880050f8e2764096401b8d56004c0058011003610a417787c7000a08149558479006e1eec3dc87210bea119c2c685670ad23ccc4a78495091e389448140378016004c037801b06da1aac26d8429005627244d480d70d820124240836b001601243a086ab00220bbc3e38005040a1e2c478886511520e940e1821d081a02c40e080391b0a2ea40dc80371c4900e60cb88ff177100de9a9845a80571db43b493fd1122065c5ae401b8502004c4e492ab0036310400986ab0542150403792ab002200e43f6802b02ce0044355800b05de00dc150402b800a004c01c80110d56136c19a806f0fda002c17787c7052e0a8423c85670ad200ac24a8493091e3e2ca53803c8073004c00d89c9255617645cb401b8026272403786ab0022002c3b2839f04ba136c4d4890700260044355800b0eca0e7ca389189054201bc3f6801b006f001400883350bea1edc00984db00de1f1c2b185670ad200ac33789ab062d00ae10289d9037a01540d18bc480370014008833500261aac0058765073e51c48c4825d0542150495587c70f7a08bc1be834d0ace15a42478aa91d61004e00880050f8e002c0c880130036308c35582a1081e067c309825f0eca321448b825d02ca0cd200dc01b294a036423180110f8e00dc010c0bf01e1006e61180050322004c061801100161aac1508c85006a067a009c191002600443e3845d0f764f54873843d000a07147b99079073a4bdc4a6864a802700443e3845d0f7601149ea90e7087a001433784ed038a033c1a9823d025900460098191002200ec010801b0f02013404987c7000a006c00981910eb20a840158011249a00e414087b3015100ae322835080430044009819100361d64021802b005e00ec26b893318460a8492682d505a20082021c0110026064400d87810efa1dfc002800b0076010c642813b039a061c09089b9032209b43c4804b023a534c5cb40438026064400287c7251a52bc12d887508ca010a01dc7c7087a11749f540218f8e129422887b50d31004600d823b0efe1e0411a8187047a004c0c8877d0eb21d7400287c700160a4401d807d004200bca4981cb09ae3dcc005819104da1e2435f81eb249a0a84090804b139600447ff4021802606441488281003608ec3bf8781046a061c13680050f121f1c005805729da10f42448021023a06dc92a81210095015e01d801303220a44275403b802606441488281003608ec3bf8781046a061c11e875d000a1f1c00584dd09a20534010843d08ba0fcc0469033289e0c1a010c9b9039a534c019401380361e043bf80050f8e002c813843d2236008411a823d0476126c24c81cd030e138c26a84e709b612740a6807d29a600cc009828105520b7a009c23d046a191c4958013131648da01cc2d50215008600d86470f021f1c813911b0042135401c84e3087a1dfc002800b00762e5c030814d0d32287c26f94d280531e24014403b803600e43e390272236008432384af059e125c26a84e3172e0c6c337831501fe00ea01cc7c70036191c01c866f0d3100e600d87590d821e043e390272236008403684e30efe002c02b82d706360184252814d030e00e202bc7c714c1008632387c708ca119c3da8c7280371dfc3b3800500160134010801b08ca119c3d981cd244617d4946830506da0644214802d234e159c2b48495037a015200dc021009a001402b804d00361dfc3be84db0a9200844e4800b25561e043b3875d0eb600142718077016e08dc0e6818700e101de3bf8759009a136c271801b0efa152401089c900164aac3b3875d0eb600143e38067208a1efc3a180b104c6437c038c14d02362e5c1b6878b11e222a40f2821d05e23ad2033c0cb071d006e010804d0eb2019c00d806d0d820b4c16784a480db0b7416d84a480cf001402bc1910186518a00dc021009a1df43bf84db0a92006c1f084a506fa0dd40f485bb011d01560eb80cd2019006e26d80570f8e006c16b85ba80371dfc20684e30f8e1d641f784ab05c6015c3c08767000a)))) (q (q (ReplayFast.packedGroup 6 0x33d4020804e80571aac01080110eca4aac03b800b003a3274019811300b5008616982dd0d81007e00886ab0eca4aac03b800b003a3274019806f147a044c46d8007000a0bbc0d695350c0226dc661401d805e0c0c2fa8741001600149558011073646049e885bf049600c4016801d000e1aac037803b003e375c2ab8281276224cc1b690bb004240b48a2802b05960b243c688f1090222a406484110bc603f46c68d2d169a2ea201dc02f0606004435593f326de0a040c8402f8f12002c3558011255601bc0259181005e47e409984bf04da254c48f87ed0eca1a242df8c850f1e23c4454803a805f012c95586ab002200f403b8953005e1cfa01ec6f7000e001403787ed0f1a23c4454804b230217d4355801100ee1afc4988191073a22649b78765021200f42df843b0bc61eb46c680d31751012e002800b0022001c037878905fa012c03680710dee1fb40398d2d1b1a1aac03b92ab0d7e064426a891f0d12038400d8453175101ce3f686f70f1623c44548049032e2d12038c6ab23f209b4005806f05fa01dc02587890fda4aac008878f11e222a402b84d5123e1d942df803b8bc600ec00d406d80de012c3f682fd0d56004426d8993073a1d942df806c80974aac355801100ee254c17e807109aa012a038c2fd001613540cd406f80221aa4037873b22563bd49118071229e131482b80730606071c03bc29101ad01ce037933f095101c677a873b225622f426d86ff04b612cc270890d051603a2037c78900160754003804301b204f42408007000a010c03a88fb111623e4466812100de03ac9bd8d2d043e35bc85384830d0e07dc1a285a10b3a28cc6ca872d012101be0908bc70e5a4cfc176406d83ea1e3a02fc19104da002c02bc07f033501364e4800b000a4aac355800700ea23ec44588f110ee21940088d8d1a5a01246068cf1225e41ac18c831d04da04748c5940909061b0406b844b161a083c491915907fe038a023c191002b09b40064007802a1f14002809f0016011c813844926ba193402b80d900ea23bc458800f0092017c39680071b0a36446bf804d0b9242f424040078016012400a87c5000a027c023902708924d74326910300ae036403a88ef1162191c9d18007151e2f145e38bb106aa1f2c24040078016012400a8007032d017e6068c1321122cf202bc00b000a027c0238015116e1a1200ac04700861f148138005013e002c2248057009a003c33e89d300be46b43c788f1002a36146cc9276802b1e3c47b889b11e222a443288ef0aae1e2447f803b002a006a030d1bd202635fa02fc043009a120402387c5204e001404f800b0892015c00880b50d560bbc0f392ab0c8e1e242388425019e24ac17085f513521edc34d823901de080c10e84f080af3bd4212813080ab32540838c46809b136c023c047013e076a023c19104da027c026807511e221941d48047025e0a1a023c00b013e0644136804d00ea23c443283a30ea60ea400887c5008e11b43dd8731072a22dc00380d9043a2ac405c829922b1013604f804b809a0642023c09f0322011c003804c808f0644136800b008e23c403a804a808f06441368865001900f669686a10bc5004e0ab8046802300f4008877500163202008c767218222a43bf8011002600f4007800b11fe1f846344053982e33f466282291a7100f63bf87810022003c009803d0ece292c83a878f025e23c40eb9276809f1e4c11480d52a310136136807e80973cac10a403d807a1dd4008800f00961dfc6cd80130eba01340238bc9025e17a4457886b2a0a342a026c781009600f4008800f009a1c343bf87751b36004c005930325ba2f240978e2900be052c656404d8eea012c14581348097136c00887750efe003c6cd80130f02012c59481290bce22bc435944119a1012e0088647007a4aac3e2804b0f621d043a1804d009e1a6a026c0110c8e00f4025874325560502025c011007a003c911902d0efe1dd46d2803d244614cc3ac872300221f143ba877d1b72004c007804d06ba012c3df404d807a488c2a092ab00220134027c2330b55013601e92230a6600443e286470eea003c3be8db900261a6c025c64d00961f2c6b1404b916622ec8de8dae807b1e0401e8043800a002201ec0110026003c00587750f021df43bf8db91b3636ec0ea8cd11b4a1a8c9cd88a720f9004e3ba8d9700260a1c00887750ece1df401d878d11ee226c478886511de155c00580130f02003c33e877f003609b40768015916235fc0248d91197228cc6068d8517520bc4240810304de09c4807874b023e1b44352857701be169445280148077136c01ac1a31b21006e0ea8f2b1971004e00887c500061dd46cb401180361e0401a80110ece1e3c47888650026064413693811971004e3c0801b000a002400880350ece1e3c47788b111e221946c6877d0efe004c6bf8d911972361408193810c9e1d2c13680ed05e100de00581d4806b00d43c0801b0efe00ec01b85c1032221c4661403b8016012201bc01b0ece0f2201ac00b0ece006c002878f11e222a43c0800900261dfc47f907d18d24dec5d6401b8eea365c00d8035006e004c3ba877d1b721a8c6dd4037802200dc1c187750efe1d9c2098da4806f1dd43c08cd0806b1dd43c08cd10eea365c01a80370b8200441c187750efa36e43c0877f0ece1d643ab81352052) (ReplayFast.packedGroup 6 0x4d04050800b00fe112c00f86691d8a118c0ea80a5074a218c436911d007e3c8c0388407008100fe01f8407009d012e9a0808d0f9a49743459064808f4d041bb808d2682011c11a864706fa1f343d184970016028427184db029a28ec5ac4047a68201dc1bb8047129e074c01c4047808e0ddc9a0808c808f4d0400580a10c8e0dfc24991ad0096010c02080471c4e138c01e404b8c8e124c8d6934100e6191c249837f00160ddc9a0801f014201fc3e6804b00f2019c07881b900be0e2c04d88a7217e138c02d409b80ce172445c911d214a188c211864d0a660ba404d92d50f79012e1bf8647017a012c078804f04a6138c02640bd803e1724249807f0f9a41ac99d88630c9a1efc15e80c123b101fe9a0807f0016022a03fc0bd0c6201fa05ec66d0cde038c08e80bd00fe230c322957f256502f6071811d1cfe118c05e957d15a5038e0719341023a1f3420680a10c8a1a7c34c902f13c9038e24c89ec80ff4d04005807e81c3015480a80728133028412182030131037e061800912220314018802d1bed03763e28a3f1c260042063c0090186031a002c0af0146001206cc5190901035e28e848081ab13dc24040d38c2e192a066c6170bbd032630b81cc800b18dc00240c78c720012062c63b0009030e2a38004817f153400240bb8c4e001205cc5db000902d62ee80048167190400240b18c7e0012057c5d50009003e334800e80274aac00940ab897a093a054d2ab02ad029eab59306814b0e141c1804e814719c4002401d843e00aa001c003003902860018b28813f000c0c9408b8006022a04ec0031b71026e0018c7e812b000c04a409380061012048c00320b901460018050811f000c1ec408d800604d2043c0030cb10216001895c8103000c55b407f8006472a03ec003289901ee001905280f3000c4d94077800629ca03ac0031b0101ce0018da480e3000c67c406f800631ba036c0031a8d01ae0018d7880d3000c5e44067800630fa02fc0031865016e0018c6680b3000c65d40578006309a02ac0031b69014e0018d0a809f000c645404d800633ca025c00313f901260018cd0808f000c5b9404380062d42020c003176500fe0018b60807b000c5d540398006309200ac82b211622ac7df400d800636ea003d4e30007003400a8007072a000c0c882810522440c3c088bf0d7a1d92003c0070005005600180070006138c03a88f110ca005401c403b8b9e001201cc00b008d00d63b2855d26e2132c220937105fa06ea018c635000900be10c8123030500ae95481dd228d00a609791ae804309b40bf400f801e19bc01f401f801e001200ec42f1b69001e003828b09c6017a00dc1f10a9100263218005804236bc00184e3003e00240028191052a0a0c52884391629001605080211b5e2ee400d8123000a002433e94a301ee1bca002c021001600140018c76800b000c0c58bb900164bac0a68021000a34ec6c38219273e02149dd952707060e2440c88af032a20bc53681ed037e2094408816d0be63a7c4fb801c804300243e4877524a10076042881902460664034819500b214549678e27272205640ae88af070e20bc03581bf104a02cc25884ef0a163ad2004c005001600246d38d3918ea2ee467e821f269e36bc9bd8d8501ee0e14897886710d6113447d8075198900269a78021000a00740048dae8043002c5dc8daf00924dec0808d85003f305c27181ce803b00749a78dae803b0284001807511f223340028d391b4e2ee458884e31ad900169a080051b5d006e0058c74802f000c6cb401581e6000a006c4e30005001e21480038006010c03a88fb111623e4466806f000e00140068d2d1b1a04846ca8d91175228cc3968769043e429c6068b4d010e0d1424090ad0d0e07dc2bb80e5012100360018043024201bc005800d00922f1c5e293a3151e0ffc3968b3d010e120400a899117610056005804900ea23c44548faf0071003600181210016065c02440038022002c35592ab002a01d447888a90006005c006840b11cd0036432819104da0a2c006401780221aac00a83950eca16fc001825700e9000e3558077002a4aac008801704da0644360840b09aa1d94001846d024a00cc08a843f05921a9a001c01704da064435584d5002a4aac20586c100ee00440268003026e026c3cf80330fb2322417b8067019e11d40bd82c9087d005e00a87890016005c0ea807511e221948978cf0802f005403a88f110ca1e2495586ab0022002c236839504fa07541d48287043a0ffc8ac843f002e0afc7b74015800a002c00e878900de007c69693fd0f1e23c44328015003632e401090a103a900863c788fb111623bc43688f110ee1c3c020804f1f59006e1b68789003500563c4826d0036219400a8034803f002c355806f003e1bdc1b6902904da00840d184db00ad008663d934d09ea2d7200fc0110016007464e8077000a1e4447888fb10ca21dc454888b0bc623fc2df801509d6007c01684350052014c14086ab00061e7c1b0401581da136c3408014803f004435580050f2223c445485e30b7e1d9495580770016007464e8033022e1d342f5907d11fe23ec44588ef10da21dc43284eb145a079402a801f004209b401440218d5600840088765255601dc005801d193a00cc08b84eb145a02840378a3d000e0014387802b168e454c4db8839197a)) (q (ReplayFast.packedGroup 6 0xe00a900480030034007800b012201a4004800300a615d40428005000206d40ad81690091000e20b8002801f003400e803900a61aac03f8018801701a400b800d00160754045800f003a015c01c80530d560e1400c85c3037203044138863024e077a007c00b03aa01a400b800d002200bc3e3800101120694029400d8026003c006872d002e01cc02b805500d2006c03d801f00da002c0ea808b217e008402e401f802e003439680570b02012400581d5011641b200dc073002e002c0ea808b02c1004e007800d0e5a015c034857500a6007c00b800b00221f140d281d4801f005c039801b003e191c955907d114e22e400785330a82018c030864d001600443e2801303aa28fc34d8ac10001003e039801709b6006c32386ab0e4e003c005801122e24e140ea808b084a02749768a3f01aa2df2007c6ab09aa003c00d801f122200b40668011100d006e03980170d564aac00d800901861c9c17484db09aa139c83e88a7001644749c281d5013a1dbc06a82270c9a031c01881b5016a47d4019830300a5006e00b84db00aa01cc327907d114e010c033400fa556005c054800b00d2014c00781d4803302bc06f400f801e04ac004400f8d56139ca82812b10c6030c88e872705d20bec8fa81b50096031405a8032800700440038009014602bc6cf80048003001c001801b071a00044dc80188003000c00d800f003e1f14000801100e201d40d280408037000c3e28001000e006caba801d00e5006e00580810006007c00080a10022006c003800b004601c41b3957a8047001c323801f0f8a002c0d2804106ce45c200dc04d1a5a485401e4003800e028400b81290022000c00d93d50f9e19340049411114e22bc45c886b216206d490d8f728037002c0a68243013e3a7a001c0530142005c09490c8800300040018d8d000e17cc0508011001602040a68093007a3ac474f8a350486009c24c80590f8e252c3d181ff00560022001c00100160534050931d11522324094825300aa000c03480490436193474f894b0485003e1bf80068003008c2f980070c8e1f14008800b0d322984326866f0b5e003c04080f50002080c01287c508da440c00d839527560d3c1008c4a804b007c2f980468003001c32387c500021a62011c5f30046001c32387c50022002c040814d01ea009481e8eb7006a37440778001145d00d606c80d71d6a02ac75d40258f8a28fc11581fd0449008e26d800680371f143be85170e8a033c23787ba80271f1400890fd0f7201f4a024007800e0234009810100a5004e00d808d001607540099067016601a402280168027008c005805b0036007c0ea8069010a004c8478161036a001403940238016006c00f81d500d204bc009401b804621a4456801b002e170c005808b0bd1008e00d801700220234003800b03aa01a401a812b00a5006e003808d0016075400d802300be014a011c0250d564dc422080830a6653b443188b901c1006e01280730b92001c355808d0016075400d9371031a020a00dc053004a01cc2e4800700160754034803f001607540298385004a01cc046800702220e94136811d23f2137400d802301f6019406a809c80470154047921e8027001c0468077002e00ec05984e920ce021426b8023123e004a011c06d00aa001c355807709ba135c047806f010e008a022c7c7070a1784a82812f0022218c00381a511724474833804f02c201cc3558417001602bc98d95090146182c307894b014e0974765402f8012419a015c04511bd007601b80250122015c034802b00da00bc00e8054805f015c01780770f42261a017d57b00a100ae0158049004a005c01b8091012e01aa015c0370742009404584b900ae00dc015807700d201b403c80a1043207740174079872a1e1c0bc83ff076e134c91d81ab08d2199c39683bf24f626a4006402b80d201b402a8085005501ae0519406804b138c0358025011901ae03c898109ba1de403585cd012a08248bc84d701964534a6d40958e12053a03cc98109c613743bc806b0e061bf43548255029e13a43608213282a02b2035c40109c605f40464067813a1dbc06a822680cb327c03b84e300d601a4029801f0372268400f86450eb61d7c22385d303a217143e98f310a6a273c006404f8f3a4e1403280db0a66193405d804f237a013201ac6ab006a4db4068405b8016023400381d500b60ba417e805300ce01e4058807f80d204ac00b40798016001c355801105de0754046879d01a601a403c844b0f761ef439d80a30d0200442d9808f1d6e04bc04a82e51ff501e604584a280cf002c046800700b60bf402982fb05d21aac0ea80770f4202cca76844709d2019c26e91f909ae17bc03780790192447c0fc80b71e2a04e404c4079811e16cc03481b91e7101be3c089230ec9019e13690d700bf06e4034405b811a1e84145833d066e0de48f4404fa37a18840dc803c809702e405f80c4808722e40708533270900fe060886280034d0401f83f90092007c9a0864d0142002c3348001008601bc3b9815f270e06e41bf80668003191c3e692f700fe013c000804b00e1013e020804b8b92091a000c07f214221a4416933b0372000403e404780d2014c34e8072807f011c9a087cd0096191c01f90eb094a083c11e868f06fe055401b804f018600e2027c07f00d253e4029403f808e) (q (ReplayFast.packedGroup 1 0x2c0348017012200042e1800300a606e49a2933b0052083c042864d08960372001c0170002003c005809100da01a42ba8055000606d420480970091) (ReplayFast.packedGroup 0 0x9a7800109c6001a000c007006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35803 : (runProg 6 (evenMask 217) (s35803,get4 s35803 0) p35803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35803 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3388,(R (R Z7829 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4434,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1429 84),Z5266,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2212 u44 44),Z6833,(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3613,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4740 u78 78),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5415 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1064,Z4857,Z1064,Z1064⟩,⟨Z1793,Z5568,Z1793,Z1793⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z7297 u28 28),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z540,Z4204,Z540,Z540⟩,⟨Z1235,(R Z4987 u78 78),Z1235,Z1235⟩,⟨(R u7 Z1996 7),Z5759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7581,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4506,Z775,Z775⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5304 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6880 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z292,Z3689,Z292,Z292⟩,⟨(R Z938 u20 20),Z4782,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1651,Z5447,Z1651,Z1651⟩,⟨Z2507,Z7080,Z2507,Z2507⟩⟩,⟨⟨Z450,Z3988,Z450,Z450⟩,⟨(R u54 Z1095 54),Z4894,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R Z5605 u56 56) u120 120),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7349 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z577,Z4286,Z577,Z577⟩,⟨Z1288,(R Z5013 u78 78),Z1288,Z1288⟩,⟨Z2048,(R (R Z5811 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 Z3209 126),Z7630,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u78 78),Z4602,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u126 Z1535 126),Z5340,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6925,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3752,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1001 84),Z4803,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5477,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7179,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z480,(R Z4054 u78 78),Z480,Z480⟩,⟨(R u7 Z1132 7),(R Z4939 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z5636,Z1900,Z1900⟩,⟨(R u127 Z2865 127),(R Z7413 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z637,Z4334,Z637,Z637⟩,⟨Z1341,(R Z5040 u78 78),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7701 u44 44) u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3550,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z4698 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1585,Z5377,Z1585,Z1585⟩,⟨Z2428,(R Z6982 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1019 84),Z4834,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u114 (R u98 Z1754 98) 114),(R (R Z5529 u56 56) u120 120),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2651,(R Z7250 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z509,(R Z4094 u78 78),Z509,Z509⟩,⟨(R u71 Z1172 71),(R Z4964 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1946 u34 34) u46 46),Z5703,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z2962 121),(R (R Z7497 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4383,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1384,(R (R Z5232 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2136,Z6772,Z2136,Z2136⟩,⟨Z3337,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R (R Z7844 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4452,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1434 84),Z5272,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2233,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2233,Z2233⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3618,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z902 84),(R Z4744 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,(R (R Z5428 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2482,(R (R Z7033 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z415 65),Z3915,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1073,Z4863,Z1073,Z1073⟩,⟨Z1805,(R (R Z5581 u56 56) u120 120),Z1805,Z1805⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7309,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z545,Z4256,Z545,Z545⟩,⟨(R u57 Z1245 57),(R Z4992 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7592 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z780,(R (R Z4544 u56 56) u120 120),Z780,Z780⟩,⟨Z1481,Z5313,Z1481,Z1481⟩,⟨Z2325,(R (R Z6897 u44 44) u108 108),Z2325,Z2325⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z944 84),Z4787,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1655,Z5459,Z1655,Z1655⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z7124 u44 44) u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z456,Z4002,Z456,Z456⟩,⟨Z1107,(R (R Z4901 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u98 Z1856 98),Z5610,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z2771 u125 125),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z593,(R (R Z4301 u56 56) u120 120),Z593,Z593⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z5821,Z2058,Z2058⟩,⟨(R u127 Z3244 127),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z810 u78 78),Z4614,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1547 u78 78),Z5345,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u126 Z2391 126),Z6937,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1005 84),Z4809,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1701 65),(R (R Z5491 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z7193,Z2620,Z2620⟩⟩,⟨⟨(R Z487 u78 78),(R Z4062 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u7 Z1141 7),(R Z4945 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1909,Z5659,Z1909,Z1909⟩,⟨(R Z2874 u120 120),(R Z7444 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z646 u78 78),Z4350,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1363 u28 28),(R (R (R Z5054 u56 56) u78 78) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z6727 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R (R Z7727 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨Z156,Z3569,Z156,Z156⟩,⟨(R u65 Z856 65),(R (R Z4710 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1590,Z5382,Z1590,Z1590⟩,⟨(R u127 Z2433 127),(R Z6992 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨(R u114 (R u98 Z1758 98) 114),(R (R Z5539 u56 56) u120 120),(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2659,(R (R Z7261 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨Z517,(R Z4106 u78 78),Z517,Z517⟩,⟨Z1182,(R Z4971 u78 78),Z1182,Z1182⟩,⟨(R u98 Z1957 98),(R (R Z5714 u56 56) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3020 57),(R (R Z7518 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4394,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1389,Z5239,Z1389,Z1389⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6794,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3352,(R (R Z7778 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z761,Z4462,Z761,Z761⟩,⟨Z1439,Z5278,Z1439,Z1439⟩,⟨(R Z2239 u108 108),(R (R Z6852 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z247,Z3642,Z247,Z247⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4749 u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1640,Z5433,Z1640,Z1640⟩,⟨Z2495,Z7059,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z424 65),Z3943,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,Z4871,Z1077,Z1077⟩,⟨Z1816,Z5591,Z1816,Z1816⟩,⟨(R u54 Z2726 54),Z7325,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z551,Z4264,Z551,Z551⟩,⟨(R u121 Z1270 121),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7601 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,Z4576,Z790,Z790⟩,⟨Z1490,(R (R Z5324 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2336,Z6906,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z317 7),Z3716,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z952 84),Z4794,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,⟨Z1114,(R Z4924 u78 78),Z1114,Z1114⟩,⟨(R Z1869 u108 108),Z5617,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,Z7377,Z2825,Z2825⟩⟩,⟨⟨(R Z597 u108 108),Z4306,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1322,(R (R (R Z5026 u56 56) u78 78) u120 120),Z1322,Z1322⟩,⟨Z2074,(R (R Z5844 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u127 Z3254 127),(R (R Z7669 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3506,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u1 Z821 1),(R (R Z4640 u56 56) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1556,Z5353,Z1556,Z1556⟩,⟨Z2403,(R (R Z6955 u44 44) u108 108),Z2403,Z2403⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R u84 Z1009 84),Z4814,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u114 (R u98 Z1741 98) 114),(R (R Z5506 u56 56) u120 120),(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2633,(R (R Z7211 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R Z491 u78 78),(R Z4072 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u7 Z1149 7),(R Z4950 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,(R (R Z5669 u56 56) u120 120),Z1920,Z1920⟩,⟨(R u57 Z2945 57),(R (R Z7457 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z651,(R (R Z4359 u56 56) u120 120),Z651,Z651⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨(R u121 Z2117 121),(R (R Z6744 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7738 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3575,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z881,(R (R Z4723 u56 56) u120 120),Z881,Z881⟩,⟨(R u127 Z1595 127),Z5390,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2439 127),(R Z6999 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3859,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1049,Z4845,Z1049,Z1049⟩,⟨Z1768,(R (R Z5548 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2663,Z7275,Z2663,Z2663⟩⟩,⟨⟨Z522,(R (R (R Z4112 u56 56) u78 78) u120 120),Z522,Z522⟩,⟨(R u84 Z1209 84),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1974 u118 118),(R (R Z5735 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7535 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4410 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨(R (R Z2185 u108 108) u122 122),Z6807,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3372,(R (R Z7793 u44 44) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z770,Z4482,Z770,Z770⟩,⟨Z1459,Z5290,Z1459,Z1459⟩,⟨Z2308,(R (R Z6870 u44 44) u108 108),Z2308,Z2308⟩⟩,⟨⟨Z269,Z3653,Z269,Z269⟩,⟨Z917,Z4771,Z917,Z917⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨(R Z2503 u108 108),(R Z7072 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3974 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u54 Z1083 54),Z4884,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R Z2745 u61 61),(R (R Z7339 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4276,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1277 121),(R Z5007 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R (R Z5793 u56 56) u120 120),Z2030,Z2030⟩,⟨(R (R Z3120 u108 108) u122 122),Z7616,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3473,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,(R (R Z4580 u56 56) u120 120),Z802,Z802⟩,⟨(R Z1498 u125 125),Z5332,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z6919,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3733,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),Z4799,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1678 1),(R (R Z5470 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),(R (R Z7167 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z464,Z4032,Z464,Z464⟩,⟨(R Z1125 u118 118),(R Z4932 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1883,(R (R Z5629 u56 56) u120 120),Z1883,Z1883⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7388 u44 44) u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z609,Z4320,Z609,Z609⟩,⟨(R Z1337 u122 122),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2080 u120 120),(R (R Z5866 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7690 u28 28),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3524,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z4662 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1579 u63 63),Z5366,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2412,Z6968,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z338 7),Z3803,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1014 84),Z4824,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u98 Z1749 98),Z5516,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2642,(R (R Z7234 u44 44) u108 108),Z2642,Z2642⟩⟩,⟨⟨Z497,(R Z4084 u78 78),Z497,Z497⟩,⟨(R u71 Z1165 71),(R Z4958 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1927 54),Z5689,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2955 121),(R (R Z7484 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4370,Z663,Z663⟩,⟨Z1375,Z5222,Z1375,Z1375⟩,⟨(R u121 Z2125 121),(R (R Z6760 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,(R Z7757 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3593,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4736 u78 78),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1606,(R (R Z5400 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u127 Z2446 127),Z7006,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z370 71),Z3863,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1054,Z4850,Z1054,Z1054⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨Z2674,(R (R Z7283 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z529,Z4195,Z529,Z529⟩,⟨(R u84 Z1220 84),(R Z4982 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),(R (R Z7557 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4414,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1425 84),(R (R Z5255 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2204,Z6818,Z2204,Z2204⟩,⟨Z3382,Z7821,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,Z7834,(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4438,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1430,Z5268,Z1430,Z1430⟩,⟨(R Z2213 u44 44),(R (R Z6835 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3614,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z897 114),(R Z4741 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5418,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7027 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1067,Z4859,Z1067,Z1067⟩,⟨Z1796,(R (R Z5569 u56 56) u120 120),Z1796,Z1796⟩,⟨(R u84 Z2701 84),Z7298,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z541,(R (R Z4243 u56 56) u120 120),Z541,Z541⟩,⟨(R u57 Z1239 57),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5761,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R (R Z7584 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z777,Z4514,Z777,Z777⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5307 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6882,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R Z294 u78 78),Z3691,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z940 u20 20),Z4784,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1652,(R (R Z5451 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u57 Z2518 57),(R (R Z7091 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z452,Z3990,Z452,Z452⟩,⟨Z1103,(R (R Z4895 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u98 Z1845 98),Z5606,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7353 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z578,Z4288,Z578,Z578⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5014 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2053 u56 56),Z5812,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7636,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z807 u78 78),Z4604,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u126 Z1539 126),Z5341,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3756,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1002 84),Z4805,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5478 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2613,Z7181,Z2613,Z2613⟩⟩,⟨⟨Z481,(R Z4056 u78 78),Z481,Z481⟩,⟨(R u7 Z1135 7),(R Z4940 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,(R (R Z5644 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u127 Z2866 127),(R (R Z7419 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z638,Z4338,Z638,Z638⟩,⟨Z1355,(R Z5047 u78 78),Z1355,Z1355⟩,⟨(R u57 Z2089 57),Z6720,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7713,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z4699 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1586 127),Z5378,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2429,Z6985,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1020 84),(R (R Z4835 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5530,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2655,(R Z7252 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z512,(R Z4096 u78 78),Z512,Z512⟩,⟨(R u71 Z1174 71),(R Z4966 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z1951 98),(R (R Z5705 u56 56) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2963 121),(R Z7502 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z705,Z4386,Z705,Z705⟩,⟨Z1386,Z5233,Z1386,Z1386⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R Z6775 u44 44) u108 108),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3339,(R Z7768 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R (R Z7845 u44 44) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R Z4458 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1435 84),Z5273,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2236 u108 108),(R Z6845 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3619,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4746 u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1637,Z5429,Z1637,Z1637⟩,⟨Z2484,(R Z7043 u28 28),Z2484,Z2484⟩⟩,⟨⟨(R u65 Z418 65),Z3919,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1074,Z4864,Z1074,Z1074⟩,⟨Z1813,(R (R Z5584 u56 56) u120 120),Z1813,Z1813⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z7310 u28 28),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z546,Z4258,Z546,Z546⟩,⟨(R u57 Z1248 57),(R Z4995 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),Z5770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z782,Z4554,Z782,Z782⟩,⟨Z1484,Z5314,Z1484,Z1484⟩,⟨Z2326,Z6901,Z2326,Z2326⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z945 84),Z4790,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1656,(R (R Z5461 u56 56) u120 120),Z1656,Z1656⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7128 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z457,Z4004,Z457,Z457⟩,⟨Z1108,(R Z4921 u78 78),Z1108,Z1108⟩,⟨(R u98 Z1857 98),Z5613,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7363,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4302 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1315,(R Z5019 u78 78),Z1315,Z1315⟩,⟨Z2061,(R (R Z5829 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u127 Z3245 127),(R Z7650 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z811,Z4630,Z811,Z811⟩,⟨Z1553,Z5347,Z1553,Z1553⟩,⟨(R Z2396 u78 78),Z6939,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1006 84),(R (R Z4810 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R (R Z7198 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R Z488 u78 78),(R Z4064 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u7 Z1143 7),(R Z4947 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1911,(R (R Z5660 u56 56) u120 120),Z1911,Z1911⟩,⟨(R u57 Z2939 57),(R Z7446 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4354,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1364 u28 28),Z5198,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2097 57),Z6728,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R (R Z7729 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3570,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z859,(R (R Z4711 u56 56) u120 120),Z859,Z859⟩,⟨Z1591,Z5385,Z1591,Z1591⟩,⟨Z2434,(R Z6994 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1032,Z4840,Z1032,Z1032⟩,⟨(R u98 Z1760 98),Z5543,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2660,Z7272,Z2660,Z2660⟩⟩,⟨⟨Z518,(R Z4108 u78 78),Z518,Z518⟩,⟨(R Z1203 u20 20),(R Z4972 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u98 Z1961 98),(R (R Z5722 u56 56) u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z3021 57),(R Z7524 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z6795,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨Z3353,(R (R Z7783 u44 44) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z762,Z4464,Z762,Z762⟩,⟨(R u84 Z1440 84),(R (R Z5282 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2240 u108 108),Z6853,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z262,Z3645,Z262,Z262⟩,⟨(R u114 Z908 114),Z4768,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1641,Z5434,Z1641,Z1641⟩,⟨Z2500,(R (R Z7064 u44 44) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z427 65),Z3947,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,(R (R Z4873 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1817,(R (R Z5595 u56 56) u120 120),Z1817,Z1817⟩,⟨(R u54 Z2729 54),(R (R Z7328 u44 44) u108 108),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z557,Z4266,Z557,Z557⟩,⟨(R u121 Z1271 121),(R Z5000 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3115,Z7612,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z791,(R (R Z4577 u56 56) u120 120),Z791,Z791⟩,⟨(R Z1495 u125 125),Z5325,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6910,Z2339,Z2339⟩⟩,⟨⟨(R u71 Z318 71),Z3718,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z958,Z4795,Z958,Z958⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z461,Z4018,Z461,Z461⟩,⟨Z1116,(R Z4925 u78 78),Z1116,Z1116⟩,⟨Z1871,(R (R Z5622 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2837,Z7378,Z2837,Z2837⟩⟩,⟨⟨(R Z598 u108 108),Z4308,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1326,(R Z5027 u78 78),Z1326,Z1326⟩,⟨(R Z2077 u120 120),(R (R Z5847 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u127 Z3255 127),Z7671,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3517,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u1 Z823 1),Z4642,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1558,Z5355,Z1558,Z1558⟩,⟨Z2405,(R Z6961 u28 28),Z2405,Z2405⟩⟩,⟨⟨(R u7 Z335 7),Z3784,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1010 84),Z4816,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z1743 98),Z5511,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2634,Z7220,Z2634,Z2634⟩⟩,⟨⟨(R Z492 u78 78),(R Z4074 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u71 Z1158 71),(R Z4952 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1922,Z5670,Z1922,Z1922⟩,⟨(R u57 Z2946 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,(R (R Z4360 u56 56) u120 120),Z653,Z653⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7749 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3579,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z885 u20 20),(R (R Z4724 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1597 127),Z5392,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),(R Z7000 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3860,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1050,(R (R Z4846 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1770,Z5549,Z1770,Z1770⟩,⟨Z2664,Z7276,Z2664,Z2664⟩⟩,⟨⟨Z523,(R Z4114 u78 78),Z523,Z523⟩,⟨Z1210,(R Z4977 u78 78),Z1210,Z1210⟩,⟨(R u7 Z1981 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z7547,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4411 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1421,Z5247,Z1421,Z1421⟩,⟨Z2189,(R Z6808 u28 28),Z2189,Z2189⟩,⟨Z3373,Z7818,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4494,Z771,Z771⟩,⟨Z1461,Z5294,Z1461,Z1461⟩,⟨Z2310,(R (R Z6874 u44 44) u108 108),Z2310,Z2310⟩⟩,⟨⟨Z270,Z3656,Z270,Z270⟩,⟨Z928,Z4774,Z928,Z928⟩,⟨Z1646,Z5444,Z1646,Z1646⟩,⟨Z2504,Z7073,Z2504,Z2504⟩⟩,⟨⟨Z436,(R Z3976 u78 78),Z436,Z436⟩,⟨Z1088,Z4885,Z1088,Z1088⟩,⟨Z1828,Z5600,Z1828,Z1828⟩,⟨Z2757,Z7341,Z2757,Z2757⟩⟩,⟨⟨Z573,Z4278,Z573,Z573⟩,⟨(R u121 Z1279 121),(R Z5008 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2032,Z5794,Z2032,Z2032⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7623 u44 44) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3475,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z803,Z4582,Z803,Z803⟩,⟨(R Z1499 u125 125),Z5333,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z6920,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3735,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z998 84),Z4800,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1680 u34 34),Z5471,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u114 (R u98 Z2589 98) 114),(R (R Z7168 u44 44) u108 108),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩⟩,⟨⟨Z469,(R (R Z4038 u56 56) u120 120),Z469,Z469⟩,⟨(R Z1126 u118 118),(R Z4933 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1885,Z5630,Z1885,Z1885⟩,⟨(R u127 Z2862 127),(R (R Z7392 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z620,Z4322,Z620,Z620⟩,⟨(R Z1338 u122 122),(R Z5037 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2081 u120 120),(R (R Z5869 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7692 u28 28),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z4663 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1580,(R (R Z5370 u56 56) u120 120),Z1580,Z1580⟩,⟨Z2423,(R Z6972 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z339 7),Z3821,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1015 84),Z4826,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R (R Z5518 u56 56) u120 120),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2645,Z7241,Z2645,Z2645⟩⟩,⟨⟨Z499,(R Z4086 u78 78),Z499,Z499⟩,⟨(R u71 Z1167 71),(R Z4959 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,(R (R Z5690 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z7485 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4372,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1377,Z5224,Z1377,Z1377⟩,⟨(R u121 Z2126 121),Z6761,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3595,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z4737 u78 78),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1614,(R (R Z5409 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2449,Z7017,Z2449,Z2449⟩⟩,⟨⟨Z386,Z3864,Z386,Z386⟩,⟨Z1056,Z4851,Z1056,Z1056⟩,⟨Z1790,Z5559,Z1790,Z1790⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7287 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨Z1222,(R Z4983 u78 78),Z1222,Z1222⟩,⟨(R u7 Z1990 7),Z5756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),(R (R Z7561 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1426,Z5261,Z1426,Z1426⟩,⟨Z2207,(R Z6819 u28 28),Z2207,Z2207⟩,⟨Z3384,(R (R Z7823 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3412,(R (R Z7837 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4440,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1431 84),Z5269,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2226,(R Z6839 u28 28),Z2226,Z2226⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3615,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 Z899 114),(R Z4742 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1633,Z5421,Z1633,Z1633⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7031 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z3895,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1070,Z4860,Z1070,Z1070⟩,⟨Z1799,Z5570,Z1799,Z1799⟩,⟨(R u84 Z2702 84),Z7300,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z543,(R (R Z4244 u56 56) u120 120),Z543,Z543⟩,⟨(R u57 Z1242 57),(R Z4989 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z778,(R (R Z4542 u56 56) u120 120),Z778,Z778⟩,⟨Z1475,Z5308,Z1475,Z1475⟩,⟨(R Z2321 u61 61),(R Z6891 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R Z295 u78 78),Z3696,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z941 u20 20),Z4785,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1653,Z5452,Z1653,Z1653⟩,⟨(R u57 Z2521 57),(R (R Z7103 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,⟨Z1104,(R (R Z4898 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u98 Z1847 98),Z5608,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7355 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z583,Z4294,Z583,Z583⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5016 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2054 u56 56),(R (R Z5814 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 Z3242 127),(R (R Z7639 u44 44) u108 108),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z808 u78 78),(R (R Z4610 u56 56) u120 120),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u126 Z1541 126),Z5342,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R (R Z6928 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3757,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1003 84),Z4806,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1698 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2616,(R (R Z7184 u44 44) u108 108),Z2616,Z2616⟩⟩,⟨⟨Z482,(R Z4058 u78 78),Z482,Z482⟩,⟨(R u7 Z1137 7),(R Z4942 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,(R (R Z5647 u56 56) u120 120),Z1903,Z1903⟩,⟨(R u127 Z2868 127),(R Z7424 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z641,Z4340,Z641,Z641⟩,⟨Z1358,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u57 Z2091 57),(R Z6721 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7714 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4700 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1588 127),(R (R Z5379 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z6987,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1021 84),Z4836,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 Z1756 98),Z5532,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2656,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z514,(R Z4102 u78 78),Z514,Z514⟩,⟨(R u71 Z1175 71),(R Z4968 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,Z5709,Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7508 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4390,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1387,Z5236,Z1387,Z1387⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6783 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3341,Z7776,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3422,(R (R Z7849 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z754,(R (R Z4459 u56 56) u120 120),Z754,Z754⟩,⟨(R u84 Z1437 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2237 u108 108),(R Z6846 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3620,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z904 84),(R Z4747 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1638,Z5431,Z1638,Z1638⟩,⟨Z2488,(R (R Z7049 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u65 Z421 65),Z3935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1075,(R (R Z4865 u56 56) u120 120),Z1075,Z1075⟩,⟨Z1814,Z5587,Z1814,Z1814⟩,⟨(R u84 Z2712 84),(R (R Z7316 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z547,Z4260,Z547,Z547⟩,⟨(R u121 Z1265 121),(R Z4997 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7594 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z4558,Z783,Z783⟩,⟨Z1485,Z5320,Z1485,Z1485⟩,⟨Z2332,Z6903,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z948 84),Z4791,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1657,Z5462,Z1657,Z1657⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7130 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z458,Z4010,Z458,Z458⟩,⟨Z1110,(R Z4922 u78 78),Z1110,Z1110⟩,⟨(R u98 Z1860 98),(R (R Z5614 u56 56) u120 120),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7366 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4303 u56 56) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1317,(R Z5021 u78 78),Z1317,Z1317⟩,⟨Z2067,(R (R Z5832 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u127 Z3246 127),Z7667,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3503,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z814 1),(R (R Z4638 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1554,(R (R Z5349 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2401,(R (R Z6942 u44 44) u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1007 84),Z4811,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1704 65),(R (R Z5500 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,Z7203,Z2629,Z2629⟩⟩,⟨⟨(R Z489 u78 78),(R Z4066 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u7 Z1146 7),(R Z4948 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5661,Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z7448 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4356,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1365 u28 28),Z5199,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2112 121),Z6733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3306 126),(R Z7734 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z163,Z3572,Z163,Z163⟩,⟨Z864,(R (R Z4712 u56 56) u120 120),Z864,Z864⟩,⟨(R u127 Z1592 127),(R (R Z5387 u56 56) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2435 127),(R Z6996 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3854,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1044,Z4841,Z1044,Z1044⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨Z2661,Z7273,Z2661,Z2661⟩⟩,⟨⟨Z519,(R (R (R Z4110 u56 56) u78 78) u120 120),Z519,Z519⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4974 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u98 Z1963 98),(R (R Z5729 u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3022 57),(R Z7526 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4402,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1391,Z5243,Z1391,Z1391⟩,⟨(R u98 Z2171 98),(R Z6796 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3355,(R (R Z7787 u44 44) u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z768,Z4474,Z768,Z768⟩,⟨Z1443,Z5283,Z1443,Z1443⟩,⟨Z2241,(R (R Z6865 u44 44) u108 108),Z2241,Z2241⟩⟩,⟨⟨Z267,Z3649,Z267,Z267⟩,⟨(R u114 Z909 114),Z4769,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1642,Z5435,Z1642,Z1642⟩,⟨(R Z2501 u108 108),Z7068,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3963 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u54 Z1080 54),(R (R Z4880 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2735,Z7329,Z2735,Z2735⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4274,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1274 121),(R Z5002 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R (R Z5783 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7613,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨Z794,(R (R Z4578 u56 56) u120 120),Z794,Z794⟩,⟨(R Z1496 u125 125),Z5327,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z6912,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3719,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z961,(R (R Z4796 u56 56) u120 120),Z961,Z961⟩,⟨(R u1 Z1674 1),Z5468,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2548 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z462,Z4022,Z462,Z462⟩,⟨Z1119,(R Z4927 u78 78),Z1119,Z1119⟩,⟨Z1879,Z5623,Z1879,Z1879⟩,⟨Z2838,(R (R Z7379 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z599,Z4314,Z599,Z599⟩,⟨Z1328,(R Z5029 u78 78),Z1328,Z1328⟩,⟨Z2078,(R (R Z5850 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u127 Z3256 127),Z7676,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u1 Z825 1),Z4644,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1559,(R (R Z5360 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2406,Z6964,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1011 84),Z4819,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5513,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2635,(R (R Z7223 u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨Z493,(R Z4076 u78 78),Z493,Z493⟩,⟨(R u71 Z1161 71),(R Z4954 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1923,Z5678,Z1923,Z1923⟩,⟨(R u57 Z2947 57),(R (R Z7479 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,Z4362,Z654,Z654⟩,⟨Z1372,(R (R Z5219 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u121 Z2121 121),(R Z6754 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3321,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3589,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4734 u78 78),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u127 Z1598 127),(R (R Z5394 u56 56) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2443 127),Z7002,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1051,Z4847,Z1051,Z1051⟩,⟨Z1771,Z5551,Z1771,Z1771⟩,⟨Z2665,(R (R Z7279 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z525,(R Z4116 u78 78),Z525,Z525⟩,⟨(R u84 Z1213 84),(R Z4979 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1984 7),(R (R Z5747 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7548 u44 44) u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4412 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1422 84),Z5248,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2200,(R (R Z6814 u44 44) u108 108),Z2200,Z2200⟩,⟨Z3375,(R (R Z7819 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R (R Z4502 u56 56) u120 120),Z773,Z773⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5295 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6878 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z285,Z3658,Z285,Z285⟩,⟨Z932,Z4776,Z932,Z932⟩,⟨Z1649,Z5445,Z1649,Z1649⟩,⟨(R Z2505 u108 108),Z7077,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,⟨(R u54 Z1089 54),(R (R Z4886 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨Z2758,(R Z7343 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z574,Z4282,Z574,Z574⟩,⟨(R u121 Z1280 121),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2035,(R (R Z5799 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 Z3202 126),(R (R Z7627 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,Z4590,Z804,Z804⟩,⟨(R u126 Z1530 126),(R (R Z5337 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),(R Z6922 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3737,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z999 84),Z4801,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5473,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u114 (R u98 Z2596 98) 114),Z7173,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩⟩,⟨⟨Z470,Z4042,Z470,Z470⟩,⟨(R Z1127 u118 118),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1898,Z5634,Z1898,Z1898⟩,⟨Z2863,(R Z7401 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z621,Z4327,Z621,Z621⟩,⟨(R Z1339 u122 122),(R Z5038 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2082 u120 120),Z6717,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z4666,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1583 127),Z5374,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2426 u63 63),Z6975,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1016 84),Z4828,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5519,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2647,(R (R Z7244 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z500,(R Z4090 u78 78),Z500,Z500⟩,⟨(R u71 Z1169 71),(R Z4961 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1934 54),Z5691,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4379,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1379,Z5225,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z189,Z3610,Z189,Z189⟩,⟨(R u84 Z891 84),(R Z4738 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5412 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R Z7018 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨Z1058,Z4854,Z1058,Z1058⟩,⟨Z1791,(R (R Z5563 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u114 Z2694 114),(R (R Z7288 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z535,Z4197,Z535,Z535⟩,⟨(R u84 Z1225 84),(R Z4984 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1992 7),Z5757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7562 u44 44) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4416,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1427,Z5264,Z1427,Z1427⟩,⟨Z2209,(R (R Z6825 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3385,(R (R Z7827 u44 44) u108 108),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3413,(R (R Z7843 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u71 Z748 71),Z4442,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1432,Z5270,Z1432,Z1432⟩,⟨Z2228,(R Z6841 u28 28),Z2228,Z2228⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3616,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),(R Z4743 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z5424,Z1634,Z1634⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7032 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z3899 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1072,Z4861,Z1072,Z1072⟩,⟨Z1802,(R (R Z5578 u56 56) u120 120),Z1802,Z1802⟩,⟨(R u114 Z2706 114),(R (R Z7303 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z544,Z4254,Z544,Z544⟩,⟨(R u57 Z1244 57),(R Z4991 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),(R Z7590 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,(R (R Z4543 u56 56) u120 120),Z779,Z779⟩,⟨Z1476,(R (R Z5310 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2323,Z6892,Z2323,Z2323⟩⟩,⟨⟨Z296,Z3707,Z296,Z296⟩,⟨(R Z942 u20 20),Z4786,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1654,Z5456,Z1654,Z1654⟩,⟨(R u57 Z2524 57),(R (R Z7114 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z454,Z3998,Z454,Z454⟩,⟨Z1105,Z4899,Z1105,Z1105⟩,⟨(R u98 Z1848 98),Z5609,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7357 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z584,Z4300,Z584,Z584⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5017 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2055 u56 56),(R (R Z5820 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3243 127),(R Z7645 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3498,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z809,(R (R Z4612 u56 56) u120 120),Z809,Z809⟩,⟨(R u126 Z1544 126),Z5344,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z6936 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3758,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1004 84),Z4808,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,(R Z7192 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z486,(R Z4060 u78 78),Z486,Z486⟩,⟨(R u7 Z1139 7),(R Z4944 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1905,(R (R Z5650 u56 56) u120 120),Z1905,Z1905⟩,⟨(R u127 Z2869 127),(R (R Z7440 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z644,Z4342,Z644,Z644⟩,⟨Z1361,(R (R (R Z5051 u56 56) u78 78) u120 120),Z1361,Z1361⟩,⟨(R u57 Z2093 57),Z6722,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7723 u44 44) u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1589 127),Z5380,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2432,(R (R Z6988 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1022 84),Z4838,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5535,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2658,(R Z7255 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z515,(R Z4104 u78 78),Z515,Z515⟩,⟨Z1177,(R Z4969 u78 78),Z1177,Z1177⟩,⟨(R u98 Z1955 98),Z5710,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z3018,Z7513,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z710 7),Z4391,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1388,Z5238,Z1388,Z1388⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R Z6789 u44 44) u108 108),(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,⟨Z3351,Z7777,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,Z4461,Z758,Z758⟩,⟨(R u84 Z1438 84),Z5275,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2238 u108 108),(R Z6847 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3627,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1639,Z5432,Z1639,Z1639⟩,⟨Z2489,(R Z7058 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u65 Z422 65),Z3939,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,Z4866,Z1076,Z1076⟩,⟨Z1815,Z5589,Z1815,Z1815⟩,⟨Z2719,(R Z7322 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z548,Z4262,Z548,Z548⟩,⟨(R u121 Z1268 121),(R Z4998 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7598,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z4570,Z784,Z784⟩,⟨Z1487,Z5322,Z1487,Z1487⟩,⟨Z2334,Z6905,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z314 7),Z3715,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z950 84),Z4792,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1658,Z5464,Z1658,Z1658⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7132 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,⟨Z1113,(R Z4923 u78 78),Z1113,Z1113⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7367,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4304 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1320,(R Z5025 u78 78),Z1320,Z1320⟩,⟨Z2071,(R (R Z5835 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u127 Z3247 127),Z7668,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),(R (R Z4639 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1555,Z5350,Z1555,Z1555⟩,⟨Z2402,(R Z6949 u28 28),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z333 71),Z3763,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1008 84),Z4813,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1740 98),(R (R Z5503 u56 56) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2632,Z7204,Z2632,Z2632⟩⟩,⟨⟨Z490,(R Z4068 u78 78),Z490,Z490⟩,⟨(R u7 Z1148 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,Z5665,Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4358 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1368,(R (R Z5205 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u121 Z2115 121),(R Z6738 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3317,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3574,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z869,(R (R Z4722 u56 56) u120 120),Z869,Z869⟩,⟨(R u127 Z1594 127),Z5388,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z365 71),Z3858,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,Z4842,Z1046,Z1046⟩,⟨Z1767,Z5547,Z1767,Z1767⟩,⟨Z2662,(R (R Z7274 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z520,(R (R (R Z4111 u56 56) u78 78) u120 120),Z520,Z520⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4975 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u98 Z1968 98),Z5734,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z3032 57),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4407,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1392,(R (R Z5244 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u98 Z2180 98),(R (R Z6802 u44 44) u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3357,(R (R Z7791 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z769,Z4478,Z769,Z769⟩,⟨Z1447,(R (R Z5289 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2295,Z6866,Z2295,Z2295⟩⟩,⟨⟨Z268,Z3651,Z268,Z268⟩,⟨(R u114 Z910 114),Z4770,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1643,(R (R Z5440 u56 56) u120 120),Z1643,Z1643⟩,⟨(R Z2502 u108 108),Z7069,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1082,Z4881,Z1082,Z1082⟩,⟨Z1824,Z5598,Z1824,Z1824⟩,⟨Z2738,(R Z7333 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4275,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 Z1276 121),(R Z5005 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2024,(R (R Z5786 u56 56) u120 120),Z2024,Z2024⟩,⟨(R Z3119 u122 122),(R (R Z7614 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,(R (R Z4579 u56 56) u120 120),Z801,Z801⟩,⟨(R Z1497 u125 125),Z5330,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R (R Z6913 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3722,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,Z4797,Z969,Z969⟩,⟨(R u1 Z1675 1),Z5469,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2550 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z463,Z4030,Z463,Z463⟩,⟨(R Z1124 u118 118),(R Z4928 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1882,Z5625,Z1882,Z1882⟩,⟨(R Z2848 u56 56),Z7381,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z603,Z4318,Z603,Z603⟩,⟨(R Z1336 u122 122),(R Z5032 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2079 u120 120),(R (R Z5863 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 Z3257 127),(R (R Z7683 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3521,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z827 1),Z4654,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1565,Z5365,Z1565,Z1565⟩,⟨Z2408,(R (R Z6967 u44 44) u108 108),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z337 7),Z3800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R (R Z4823 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5514,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2637,Z7227,Z2637,Z2637⟩⟩,⟨⟨Z496,(R Z4082 u78 78),Z496,Z496⟩,⟨(R u71 Z1163 71),(R Z4956 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7483 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z657,Z4364,Z657,Z657⟩,⟨Z1373,Z5220,Z1373,Z1373⟩,⟨(R u121 Z2123 121),Z6757,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3322,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3591,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4735 u78 78),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1600,Z5395,Z1600,Z1600⟩,⟨(R u127 Z2444 127),(R (R Z7005 u44 44) u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z369 71),Z3862,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1053,Z4849,Z1053,Z1053⟩,⟨Z1773,(R (R Z5556 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2666,Z7280,Z2666,Z2666⟩⟩,⟨⟨Z526,Z4194,Z526,Z526⟩,⟨(R u84 Z1219 84),(R Z4981 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7550,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4413,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1423,Z5254,Z1423,Z1423⟩,⟨Z2202,Z6815,Z2202,Z2202⟩,⟨Z3378,Z7820,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z774,(R (R Z4504 u56 56) u120 120),Z774,Z774⟩,⟨(R (R Z1470 u30 30) u61 61),Z5296,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6879 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3672,Z289,Z289⟩,⟨Z935,(R (R Z4781 u56 56) u120 120),Z935,Z935⟩,⟨Z1650,Z5446,Z1650,Z1650⟩,⟨(R Z2506 u108 108),(R (R Z7078 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z446,Z3986,Z446,Z446⟩,⟨(R u54 Z1092 54),Z4887,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1839 u34 34) u44 44),Z5604,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2761,Z7346,Z2761,Z2761⟩⟩,⟨⟨Z575,Z4283,Z575,Z575⟩,⟨Z1282,(R Z5012 u78 78),Z1282,Z1282⟩,⟨Z2041,(R (R Z5808 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u126 Z3203 126),(R (R Z7629 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z805 u78 78),Z4594,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u126 Z1533 126),Z5338,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),Z6923,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3739,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1000 84),Z4802,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5476,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R Z7178 u28 28),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,⟨(R Z1128 u118 118),(R Z4935 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1899,(R (R Z5635 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2864,(R (R Z7407 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z625,Z4330,Z625,Z625⟩,⟨(R Z1340 u122 122),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2083,Z6718,Z2083,Z2083⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7698,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5375,Z1584,Z1584⟩,⟨(R Z2427 u63 63),(R (R Z6978 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z3824,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1017 84),Z4829,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1753 98),Z5523,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2649,(R Z7248 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z503,(R Z4092 u78 78),Z503,Z503⟩,⟨(R u71 Z1171 71),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1940 54),(R (R Z5702 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4382,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1381,Z5228,Z1381,Z1381⟩,⟨Z2131,(R Z6769 u28 28),Z2131,Z2131⟩,⟨Z3333,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z194,Z3611,Z194,Z194⟩,⟨(R u84 Z892 84),(R Z4739 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5413,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z7020,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1062,(R (R Z4856 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1792,Z5564,Z1792,Z1792⟩,⟨(R u114 Z2695 114),(R (R Z7289 u44 44) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z538,Z4199,Z538,Z538⟩,⟨(R Z1232 u120 120),(R Z4986 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1995 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7563 u44 44) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4430,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1428 84),(R (R Z5265 u56 56) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2210 u44 44),Z6832,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3386,(R (R Z7828 u44 44) u108 108),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35803 ok35803)
