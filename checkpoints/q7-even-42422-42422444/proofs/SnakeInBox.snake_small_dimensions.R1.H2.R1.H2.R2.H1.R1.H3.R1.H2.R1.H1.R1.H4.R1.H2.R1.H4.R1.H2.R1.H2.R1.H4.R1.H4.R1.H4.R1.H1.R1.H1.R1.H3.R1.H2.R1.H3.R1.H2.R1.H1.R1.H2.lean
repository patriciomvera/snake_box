import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s40332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 810742498980167724) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 123152148201544) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 1130517868967493702) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9740205143287027277830) (lf 15704342535) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508069) (lf 12080414772) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1053962166686482522) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 810731500642664472) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8634058111277509328950) (lf 7449600047) (lf 7449600047)) (node (lf 1071971074416656582) (lf 1130485979774369812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 963864884028997660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 139653010145376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256201) (lf 1130512369127571492) (lf 6510256201) (lf 6510256201)) (node (lf 3277119) (lf 891820490707484740) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204357) (lf 9329115164) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 128654404042796) (lf 123705863954585) (lf 123705863954585)) (node (lf 6644392003) (lf 981896877006602316) (lf 6644392003) (lf 6644392003)) (node (lf 876621) (lf 7674476113383164837896) (lf 876621) (lf 876621))) (node (node (lf 81000833945388945089052676) (lf 123151745351687) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 7896161325630509187124) (lf 1515697) (lf 1515697)) (node (lf 129206509461699) (lf 139646433427556) (lf 129206509461699) (lf 129206509461699)) (node (lf 139654554370230) (lf 7010483400919983849484) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 3422773267) (lf 123155503644696) (lf 3422773267) (lf 3422773267)) (node (lf 1369129474381430828) (lf 117660629778496) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1130488178931875862) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 855785094605422618) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 14362001436) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 105561169920064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 1130534359494672422) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 98962757812231) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 918828890037256236) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 8634058127770183745620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943823) (lf 675614717204676616) (lf 16040943823) (lf 16040943823))) (node (node (lf 253963) (lf 1144031962157006934) (lf 253963) (lf 253963)) (node (lf 1053937981793255562) (lf 9371999930721760002100) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167947789) (lf 1130500272620437512) (lf 5167947789) (lf 5167947789)) (node (lf 69826438225983) (lf 5903633724897170210836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 7822338305145354944536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450129) (lf 116561923440716) (lf 1450129) (lf 1450129)) (node (lf 5704818709) (lf 1130493676758532122) (lf 5704818709) (lf 5704818709)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 50029859659795) (lf 8053653532) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685058221) (lf 9371927879724791709760) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1130514568956166192) (lf 69825498701911) (lf 69825498701911)) (lf 3277145))) (node (node (node (lf 7231862348606289805445) (lf 13691347020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 9371954890327439704108) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 9371927891819419615318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 7231979435594699227144) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 10200776728) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 1008906378532159542) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 828753600833699860) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 8634040080386325397528) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 119861129461846) (lf 103915996995749) (lf 103915996995749)) (node (lf 135254360342726) (lf 1130500274231050272) (lf 135254360342726) (lf 135254360342726)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 119853479051292) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 1008922871206674504) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709890896033) (lf 138004682702958) (lf 123709890896033) (lf 123709890896033)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 810731505138958360) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 128649974808648) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960491) (lf 1130517869235929162) (lf 7449960491) (lf 7449960491))) (node (node (lf 684626317392527492) (lf 1106040) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637129) (lf 7822284277342989189172) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 1144034160576086106) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 810731502521712664) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 8634085132875273601078) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 1130493676355878932) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 12080021532) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 15704342630) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704851481) (lf 1130534359360454692) (lf 5704851481) (lf 5704851481)) (node (lf 3522881) (lf 936857586492899398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 918828891312324652) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 918828887084433452) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 9371954907919625748556) (lf 15235326147) (lf 15235326147)) (node (lf 630829) (lf 828743704423596040) (lf 630829) (lf 630829))) (node (node (lf 112711552868493) (lf 112159514984524) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 954862085102796852) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1103463281693196296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056411) (lf 7305658327697637818380) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381414416) (lf 128655746220096) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6107586627) (lf 1130496975025029142) (lf 6107586627) (lf 6107586627)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 88520954912905) (lf 15704342556) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 7896161332227578953792) (lf 12416639157) (lf 12416639157)) (node (lf 1126020867820175514) (lf 1130511270018580522) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 8634031084182186917932) (lf 11476983971) (lf 11476983971)) (node (lf 116561924366530) (lf 8634085149367948017748) (lf 116561924366530) (lf 116561924366530)) (node (lf 140203773485263) (lf 828750301493461000) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 647215) (lf 1144034160575987719) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 116560447045686) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 1103489669972656136) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204310388927) (lf 828747003763834900) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108257235091) (lf 918817894920978456) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 13691027532) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 134702523695130) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244321) (lf 936849888569327652) (lf 3244321) (lf 3244321))) (node (node (lf 10404368998033136959498) (lf 112158239719452) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956079) (lf 105561170149440) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451359) (lf 1130534360165761072) (lf 69825364451359) (lf 69825364451359)) (lf 3162463))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 94566053888044) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661570228358) (lf 1008923972329013334) (lf 117661570228358) (lf 117661570228358)) (node (lf 2007267) (lf 7453367386077380771848) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 83569594826776) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846771849111306380) (lf 7822338321638029361206) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 1130494775330652172) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 855785094202769428) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 9371927857734559154200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 14362280022) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254360244374) (lf 1130512368859136032) (lf 135254360244374) (lf 135254360244374)) (node (lf 3260721) (lf 7231979454286396899370) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 123153356161052) (lf 2214846487) (lf 2214846487)) (node (lf 1144019871287591070) (lf 1008923970718318664) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140752589652128) (lf 1130517868430622782) (lf 140752589652128) (lf 140752589652128)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 963853892201398296) (lf 286731) (lf 286731)) (node (lf 35736342732817) (lf 9371765739143089799212) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595480224) (lf 1144042956669141064) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411962059) (lf 1130534362313244752) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 614411) (lf 17046790270) (lf 614411) (lf 614411)) (node (lf 1368201) (lf 963869282075738164) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385855918090) (lf 123152148234336) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 666609716973174796) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 8633895965198249279512) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 100063612010550) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 134702523645972) (lf 14027448525) (lf 14027448525)) (node (lf 3162383) (lf 7674728322658879438870) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 98962757812252) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669479) (lf 139653681234026) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967193) (lf 138001058676774) (lf 8120967193) (lf 8120967193)) (node (lf 3227973) (lf 7305793463174249873470) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 94567329103916) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079192) (lf 94564845682732) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161633475) (lf 1053954470105104460) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324271) (lf 666607517949919240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046280383705464964) (lf 116557293224020) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994736874783047434250) (lf 981883682867068980) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 2105589) (lf 882806691430170636) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 918817891968155672) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 14227767368) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 1130511268676403222) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 891813892027105312) (lf 3162395) (lf 3162395))) (node (node (lf 6789122479188201341064) (lf 981890277923356700) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 954868680964603968) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 138000118562858) (lf 14832853205) (lf 14832853205)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 963864884968865836) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366468) (lf 116556286427220) (lf 116561924366468) (lf 116561924366468)) (node (lf 1958097) (lf 7231862342004387381256) (lf 1958097) (lf 1958097))) (node (node (lf 1302673) (lf 123154362990688) (lf 1302673) (lf 1302673)) (node (lf 3288702989) (lf 12214632502) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301325) (lf 1130514566271811592) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153061709118554302) (lf 828750302298767380) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 117110136316053) (lf 8265096191712208519192) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1130512368456482842) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227943) (lf 828759099599880230) (lf 3227943) (lf 3227943))) (node (node (lf 119857170497674) (lf 116554944118812) (lf 119857170497674) (lf 119857170497674)) (node (lf 96114251527134608588390430) (lf 981896874993221704) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424395685918) (lf 138001998348358) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342687))) (node (node (node (lf 1368199) (lf 14630871130) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 100067638165556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1144031961552814166) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023651) (lf 891787499318853640) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 6715389545532692463640) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 7896161326730020814902) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 138001058463756) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 7231979442191768993812) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 1053925882802765848) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 14630568026) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120885333) (lf 1130534359092019232) (lf 8120885333) (lf 8120885333)) (node (lf 3424565) (lf 7305766433879904206896) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 128650914381852) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 117655797940296) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 1138716) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 117659287601196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 954875279242330188) (lf 4765294659) (lf 4765294659)) (node (lf 1126030764498763946) (lf 5903588682303826657288) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1663115) (lf 1053947873035026443) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 7822338320538517733428) (lf 12416491657) (lf 12416491657)) (node (lf 129206509478091) (lf 1053965466160939104) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 112160387203096) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 9371999931821271629878) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1130514567077117972) (lf 14027432081) (lf 14027432081)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))) (node (node (lf 1677893641) (lf 1144014369366392860) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322647) (lf 963875879145504832) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900407449786056728) (lf 1130512369261789222) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3211591) (lf 936853182406590526) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 98965375221812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 7822338316140471222316) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 13503584176538449985582) (lf 7231799291609604079624) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 139271) (lf 1008923973604081750) (lf 139271) (lf 139271)) (node (lf 783720904639398026) (lf 1053941275965554740) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1130493675550572552) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007229) (lf 7231979437793722482700) (lf 2007229) (lf 2007229))) (node (node (lf 29139004497941) (lf 83569595187224) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 819272) (lf 12953460909) (lf 12953460909)) (node (lf 14430134419) (lf 1130517865746268182) (lf 14430134419) (lf 14430134419)) (node (lf 3326235) (lf 7231979448788838760480) (lf 3326235) (lf 3326235))) (node (node (lf 828750302635278472) (lf 112155286896668) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526425) (lf 963875881427320896) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 1130507971886301232) (lf 14832804045) (lf 14832804045)) (lf 3539285))) (node (node (node (lf 13221601413) (lf 589835) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 1008900881242652716) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1144030862041350228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1712305) (lf 882806691161735176) (lf 1712305) (lf 1712305))) (node (node (lf 1433739) (lf 139647037456486) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 137997836861448) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17249067201) (lf 7674566191972782178324) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087250813074) (lf 9371900836136794882072) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 169328347856932) (lf 14227898452) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839052823) (lf 1130534358689366042) (lf 5839052823) (lf 5839052823)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 981902372551442460) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117047) (lf 1053954470104891464) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510338081) (lf 138002669437008) (lf 6510338081) (lf 6510338081)) (lf 3408231))) (node (node (node (lf 9739988966106397196292) (lf 819211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 112162266251316) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 1144031961552978006) (lf 5436416069) (lf 5436416069)) (node (lf 2056403) (lf 5682263784414951669772) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 7822194189957278826520) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9371900852629469298742) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 1130514566540247052) (lf 16040730831) (lf 16040730831)) (node (lf 3178761) (lf 891794096388620308) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 1053925883742339096) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 15033204832) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 134702523777060) (lf 6510272537) (lf 6510272537)) (node (lf 3408183) (lf 891817192172601406) (lf 3408183) (lf 3408183))) (node (node (lf 6375858207) (lf 7822230229749414133804) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 1053962166686400584) (lf 175926222913568) (lf 175926222913568)) (node (lf 128658095751330) (lf 1130517868833275972) (lf 128658095751330) (lf 128658095751330)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 9371756731943835041836) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 1053965465221333064) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219142) (lf 134703462727750) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731907717) (lf 15704580202) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 128654940913716) (lf 11208532105) (lf 11208532105)) (node (lf 50033081294923) (lf 119854821310554) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 7822230218754297856024) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 981884782378696758) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1130488178797658132) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551489900678) (lf 94564711235612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 15704342628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967253) (lf 1130514568150859812) (lf 8120967253) (lf 8120967253)) (node (lf 3350935) (lf 909834889216999492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 11543085063) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 11543707692) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 1008918473428697164) (lf 13356277955) (lf 13356277955)) (node (lf 876589) (lf 5534689829625983565832) (lf 876589) (lf 876589))) (node (node (lf 81000834017446539126980612) (lf 123154362794056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 8043735278220454035508) (lf 1450121) (lf 1450121)) (node (lf 129207314800843) (lf 139646433427558) (lf 129207314800843) (lf 129207314800843)) (node (lf 25233924214) (lf 7305631306099873546252) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570256915) (lf 10201366552) (lf 5570256915) (lf 5570256915)) (node (lf 1369121227842879504) (lf 119859653066816) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 3293461) (lf 7231979445490303877146) (lf 3293461) (lf 3293461))) (node (node (lf 88520954929289) (lf 14630469660) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 1130500274902138922) (lf 121510733373595) (lf 121510733373595)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 98965375451188) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 7896161321232462676012) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943859833552900) (lf 981901275053113428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 5903651732698609958920) (lf 16040943791) (lf 16040943791))) (node (node (lf 385035) (lf 119853613269003) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 134702523547656) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563640414) (lf 828744804740546580) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 83418980732527781374738436) (lf 7896125281440327368728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 117661435084876) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1130494776270176282) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 10404098780955983101962) (lf 954875276826345500) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105565801316524) (lf 1008911876358930496) (lf 105565801316524) (lf 105565801316524)) (node (lf 69825498701903) (lf 1103496269726875696) (lf 69825498701903) (lf 69825498701903)) (lf 3342681))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 1053936877919043628) (lf 12148121765) (lf 12148121765)) (node (lf 963883583311200390) (lf 1008923970986836054) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1666396739890462770) (lf 7305766411889671651336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 83567715778584) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 100062269603894) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 1130488178260787212) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 7305658332095684329492) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 963853891194765336) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996995733) (lf 123159664394326) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211594469526) (lf 138001058627616) (lf 118211594469526) (lf 118211594469526)) (node (lf 3178801) (lf 7231979452087373643814) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 119854821228572) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144030826654) (lf 1053958868151468104) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345375905) (lf 1130511271360757822) (lf 141302345375905) (lf 141302345375905)) (lf 3359091)))) (node (node (node (node (lf 286727) (lf 10201686040) (lf 286727) (lf 286727)) (node (lf 35736342749213) (lf 8043600165833586163756) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197630113) (lf 8053882952) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181262891) (lf 138002266046538) (lf 7181262891) (lf 7181262891))) (node (node (lf 106507) (lf 983051) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 864790091213045812) (lf 1450151) (lf 1450151)) (node (lf 58829979607107) (lf 1053962167626055770) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 7305577262904345001996) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 810731503863889944) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1008906380142968886) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 1130494775867523092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3260685) (lf 101165136855062) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 98960878764060) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 983142) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120868889) (lf 1130496976098770982) (lf 8120868889) (lf 8120868889)) (node (lf 3547567) (lf 108863999950918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 94567328940076) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 954857684640268332) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 1053954470105088076) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 1053954472319729740) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 9371900851529957670964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8634058124478226456714) (lf 1130484879457419272) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2105595) (lf 7453232280287582666764) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 864774698050256920) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 12885884992) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 1130500273559961622) (lf 6107586579) (lf 6107586579)) (node (lf 3277079) (lf 828759099197227040) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349909) (lf 983068) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 8043735284817523802176) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224362949183415074970) (lf 1130512369530224682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 954857687056285740) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 1008922872817385556) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203773485231) (lf 7231844327605877866504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81605370723245044590002182) (lf 1144034161448697946) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 1130511267736879112) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153061709118619886) (lf 7010456383720266088468) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117110136283283) (lf 9371864807339775852568) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 13691043916) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 138001058578458) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277089) (lf 7231979450987862016036) (lf 3277089) (lf 3277089))) (node (node (lf 120407194820755) (lf 963886874261880860) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956063) (lf 9371999937318829768768) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 138001461477438) (lf 69825364418639) (lf 69825364418639)) (lf 3211615))) (node (node (node (lf 581639) (lf 14362001419) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 1144008871808647212) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 9371954913417183887446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007251) (lf 7674728314962298044424) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 1053925882802176024) (lf 1187857) (lf 1187857)) (node (lf 846773498580074636) (lf 918834386253217846) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 1130496974353940492) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 882806691967041556) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279848181766) (lf 1008889886126374936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108003719927611542) (lf 1130514567882424352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309873) (lf 891813893100847152) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 1144037459110920220) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 117654455763016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214430625952) (lf 138001460740158) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 1008889888475185176) (lf 548875) (lf 548875)) (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 139646433427528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411962027) (lf 138004682096734) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1155211) (lf 963875882433953856) (lf 1155211) (lf 1155211)) (node (lf 12416589989) (lf 1008905279020531764) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 1053965465221365856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 9371765728147973521432) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1144014369366769718) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1130507970007253012) (lf 15101206735) (lf 15101206735)) (node (lf 3211535) (lf 7674737329858134196246) (lf 3211535) (lf 3211535))) (node (node (lf 1677910025) (lf 98964099989532) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 17046683768) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120770585) (lf 1130507971215212582) (lf 8120770585) (lf 8120770585)) (node (lf 3293509) (lf 7674728344649111994430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335443) (lf 1144008872681259052) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079184) (lf 1053936877918814252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 1053954471044661324) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 5682272789415183171592) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401546) (lf 981902375571374166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204361732267) (lf 9371927873127721943092) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1103469878763061256) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105565) (lf 909828289194442764) (lf 2105565) (lf 2105565))) (node (node (lf 14161240211) (lf 954846689523990552) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 14362001480) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1103490770423824406) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 909828290536620064) (lf 3195163) (lf 3195163))) (node (node (lf 720660063086346376) (lf 105559827677212) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526453) (lf 8634031095177303195712) (lf 12953526453) (lf 12953526453)) (node (lf 14832853197) (lf 1130534359763107882) (lf 14832853197) (lf 14832853197)) (lf 3260753))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 963864885103083564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1144030862041186388) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 828753600028393480) (lf 1958065) (lf 1958065))) (node (node (lf 1433745) (lf 1144037459715145824) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 128655075131446) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1103496267042521096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1148555360443678910) (lf 7010483405318030360596) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136283269) (lf 954846690597830680) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 117661971955796) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (node (lf 3260711) (lf 7305703377987562766374) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 1053958868151468060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732696719070564040734) (lf 1008918473160097864) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658223678075989245982) (lf 134703731900490) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490145))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 9371765743541136310324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416071) (lf 1053959967663243350) (lf 5436416071) (lf 5436416071)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 8265096208204882935862) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1130507969470382092) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 83570937593880) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 128657491050586) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167513) (lf 1130494776941264932) (lf 5839167513) (lf 5839167513)) (node (lf 3506485) (lf 7305793455477668479024) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 6715425585324827770924) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 1144031961552699464) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 1103492972534120516) (lf 7181492323) (lf 7181492323)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328721948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 119858310889516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 9371900864724097204300) (lf 5033730115) (lf 5033730115)) (node (lf 1126030764498567338) (lf 7231754255613330292744) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 1144019866924613643) (lf 1155085) (lf 1155085)) (node (lf 1515685) (lf 8043699249423435006004) (lf 1515685) (lf 1515685)) (node (lf 120410282221763) (lf 1144037459111116896) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114783959) (lf 7305604284502109274124) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 116558433779736) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 12885491776) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 1130517865612050452) (lf 15101206673) (lf 15101206673)) (node (lf 3326223) (lf 7674566195271317061658) (lf 3326223) (lf 3326223))) (node (node (lf 2214797321) (lf 12885426204) (lf 2214797321) (lf 2214797321)) (node (lf 7010591510958326464662) (lf 1008911876090298432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 7674737355146901635140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 954862086377865268) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 963886875201421396) (lf 55530505183301) (lf 55530505183301)) (node (lf 13503584176538181550126) (lf 7305586267904576503816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 117657073123414) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 98964100382772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996941) (lf 1130494775062216712) (lf 5167996941) (lf 5167996941)) (node (lf 1810621) (lf 7453376395475658784780) (lf 1810621) (lf 1810621))) (node (node (lf 46731190542357) (lf 1053925882802536472) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 15704342600) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 137998776385558) (lf 14698569923) (lf 14698569923)) (node (lf 3375389) (lf 7674701306558673305632) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635262088) (lf 116553870278684) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864792845495992472) (lf 8265123235300205346880) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008927827197329612) (lf 1130511270421233712) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3178841))) (node (node (node (lf 11074183301) (lf 1138760) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 1008900881376870444) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 981902373222563926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753461969072) (lf 891813890416492552) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695883) (lf 139646433280011) (lf 1695883) (lf 1695883)) (node (lf 103915460059277) (lf 7896071254737473241142) (lf 103915460059277) (lf 103915460059277)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105569) (lf 6272631656766815633428) (lf 2105569) (lf 2105569))) (node (node (lf 7822230218758660702340) (lf 8043744270026546003992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 169328347856916) (lf 128657088397396) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1130493677161185312) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 1008923970718318620) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117039) (lf 112158239719496) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 16443179102) (lf 53332689952801) (lf 53332689952801)) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 1138788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 117659824472116) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1008926170010091610) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056371) (lf 5903624713299868942348) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 774702705502683160) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 963870382527004726) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1130517865075179532) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 7674755343157132083220) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 9371999915328597213208) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 15033221216) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120885321) (lf 138001058660388) (lf 8120885321) (lf 8120885321)) (node (lf 3424567) (lf 909831590682116158) (lf 3424567) (lf 3424567))) (node (node (lf 10805829787) (lf 8264952087519248678956) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 119854821228616) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806309) (lf 138001863393348) (lf 6778806309) (lf 6778806309)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 9060286475) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 123153356161096) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925227) (lf 138001997611078) (lf 1925227) (lf 1925227))) (node (node (lf 10268778629) (lf 15704342539) (lf 10268778629) (lf 10268778629)) (node (lf 1368229) (lf 12080578612) (lf 1368229) (lf 1368229)) (node (lf 50032947060803) (lf 1144034160576069722) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 8043591147639215128600) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 9371927874227233570870) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1130491477332590612) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 855785094336987158) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 94566053412892) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503480342) (lf 983140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510256153) (lf 1130517866685792292) (lf 6510256153) (lf 6510256153)) (node (lf 3408193) (lf 936856486981271620) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 139649520484396) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713411) (lf 8634085144969901506636) (lf 13624713411) (lf 13624713411)) (node (lf 827469) (lf 5682263782215928414216) (lf 827469) (lf 827469))) (node (node (lf 95117487743109) (lf 123151745351691) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515657) (lf 8265096207105371308084) (lf 1515657) (lf 1515657)) (node (lf 129207314768067) (lf 1103458883646619656) (lf 129207314768067) (lf 129207314768067)) (node (lf 2089211) (lf 7674566187574735667212) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 128653061865496) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107619411) (lf 1130493676490096662) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 7305793443383040573466) (lf 3162391) (lf 3162391))) (node (node (lf 101715631349911) (lf 15033171996) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 918839883811356736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820241098) (lf 138001058709546) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 98965375615028) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 9371927890719907987540) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718415) (lf 7305604282303086018568) (lf 17114718415) (lf 17114718415))) (node (node (lf 647175) (lf 1053962166686400519) (lf 647175) (lf 647175)) (node (lf 26941055131685) (lf 12214403126) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 138001058430984) (lf 121510062301387) (lf 121510062301387)) (node (lf 1720444884563640382) (lf 7231799298206673846292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 83418980840614172431630340) (lf 918817893578801176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1130496975293464602) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7305676355290286866468) (lf 3178785) (lf 3178785))) (node (node (lf 85232590831888008332066826) (lf 112156897542172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130517867491098672) (lf 69825364451415) (lf 69825364451415)) (lf 3359067))) (node (node (node (lf 73735) (lf 14227767307) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 94566053871660) (lf 11611185285) (lf 11611185285)) (node (lf 113263053914246) (lf 1008923971121053782) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023669) (lf 7674701293364533772296) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 954846689523630104) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 1053942375476953142) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 1130491476795719692) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 6494019607249497178132) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 8265123213309972791320) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 14362116182) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254360342678) (lf 1130507970812559392) (lf 135254360342678) (lf 135254360342678)) (node (lf 3211569) (lf 7305793449980110340134) (lf 3211569) (lf 3211569))) (node (node (lf 1302559) (lf 123152013983772) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656622) (lf 116556286296136) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589652176) (lf 1130512370872401982) (lf 140752589652176) (lf 140752589652176)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 83571943997464) (lf 548871) (lf 548871)) (node (lf 35736342732825) (lf 8264961094718503436332) (lf 35736342732825) (lf 35736342732825)) (node (lf 7121298999747529801888) (lf 139646433280072) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 1138808) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 918833285130944564) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 9371999951612480929882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 9371954895824997842998) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 1130496974890811412) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293453) (lf 7305766419586253045782) (lf 3293453) (lf 3293453))) (node (node (lf 1677910037) (lf 954862082686615580) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 17046683750) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967241) (lf 1130500274633703462) (lf 8120967241) (lf 8120967241)) (node (lf 3178821) (lf 936859785516154954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 94567328956460) (lf 1204363) (lf 1204363)) (node (lf 864779649745617040) (lf 1008900880974020652) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14161600707) (lf 112158239916108) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 7305577260705321746440) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774698310208405636) (lf 963886877550231636) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90068884478223274941366282) (lf 8265105214304626065460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 1103464381204840456) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056413) (lf 7305703363693911605260) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 8633941001194523066392) (lf 10403111059) (lf 10403111059)) (node (lf 1450159) (lf 139650862661696) (lf 1450159) (lf 1450159)) (node (lf 14430150867) (lf 138001058545686) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 855785095008075808) (lf 3293463) (lf 3293463))) (node (node (lf 101715094446217) (lf 17046683676) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 8265096213702441074752) (lf 12953526455) (lf 12953526455)) (node (lf 1126020317460381850) (lf 1130514568553513002) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 864791188308672523) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 9371900847131911159852) (lf 15235080355) (lf 15235080355)) (node (lf 112163408068740) (lf 9371954912317672259668) (lf 112163408068740) (lf 112163408068740)) (node (lf 1144045712696787118) (lf 7305631303900850290696) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1187979) (lf 123152013983751) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1103490769484300296) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445881521099734106302) (lf 7305604288900155785236) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99516071190661) (lf 7896161310237346398232) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 128656551526476) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1130507970409906202) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 7305766427282834440228) (lf 3162407) (lf 3162407))) (node (node (lf 86871821664394) (lf 981901273039798300) (lf 86871821664394) (lf 86871821664394)) (node (lf 11732417495893667069982) (lf 954875276826345544) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 134703329247300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277151))) (node (node (node (lf 1122439) (lf 14362435670) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 1053936878858616876) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1053959967663226966) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007219) (lf 882780300064096264) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 83570937004056) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8633995060882726027318) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130500272888872972) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 891813891221798932) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 8634085116382599184408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 123159932829786) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272597) (lf 1130517866417356832) (lf 6510272597) (lf 6510272597)) (node (lf 3375413) (lf 101166881685552) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 8053882908) (lf 6375612447) (lf 6375612447)) (node (lf 1144019320927797406) (lf 117654589980744) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140752589553824) (lf 1130534361105285182) (lf 140752589553824) (lf 140752589553824)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 98965375057948) (lf 286739) (lf 286739)) (node (lf 35736342700049) (lf 11543314476) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602263833815416992) (lf 954875277900152908) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407411765419) (lf 5460866824533992112136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1269899) (lf 981890277923356679) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 98962757976116) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 123153356193888) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 7305586270103599759372) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1053942375477198902) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 1103489670777962516) (lf 15101206733) (lf 15101206733)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 12214255644) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 918839882200711232) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792315561036808216) (lf 1130511269750145062) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3342661) (lf 8781532989073698357310) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 12080021515) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 94566053642284) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8338874188302428700867) (lf 9371999943915899535436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291503) (lf 5903633718300100444168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 1008923973335646294) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129204227498147) (lf 1008905279289163828) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448843) (lf 1130491476527284232) (lf 5436448843) (lf 5436448843)) (node (lf 2105533) (lf 936849886958714892) (lf 2105533) (lf 2105533))) (node (node (lf 7748434236364146507923) (lf 963853888912949272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450157) (lf 14630469704) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 1130512368188047382) (lf 14698602707) (lf 14698602707)) (node (lf 3244315) (lf 936849888300892192) (lf 3244315) (lf 3244315))) (node (node (lf 828750302635278484) (lf 1053947873035026460) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 954868682172563520) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 134702523875376) (lf 15101305045) (lf 15101305045)) (lf 3342673))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 8634040091381441675308) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1144030862041202772) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 7305658325498614562824) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695889) (lf 9329115236) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 12214796342) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 1130517864806744072) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105599) (lf 7231844334202947633172) (lf 2105599) (lf 2105599))) (node (node (lf 810731505810817156) (lf 8634031073187070640152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 1130517866014703642) (lf 6376054855) (lf 6376054855)) (node (lf 3309863) (lf 855785095410728998) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 116556286296092) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 112156897542216) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 138002266783818) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 1122313) (lf 15033171979) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 105565196386356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1144031961552830550) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023603) (lf 936823495592640520) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 774702703623634968) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 954863183272247350) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1130511268005314572) (lf 14027448523) (lf 14027448523)) (node (lf 3449251) (lf 7674728321559367811092) (lf 3449251) (lf 3449251))) (node (node (lf 118208171548823) (lf 1143997876692353048) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 14630715482) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 1130496975964553252) (lf 6510272585) (lf 6510272585)) (node (lf 3522869) (lf 7674737344151785357360) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 98967589650476) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1008926169741606984) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1130514570298343492) (lf 15772442819) (lf 15772442819)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 116557561364508) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 11543543852) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 8634040108973627719756) (lf 5033746499) (lf 5033746499)) (node (lf 1126029114627145898) (lf 7305541231908302716936) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 42334217805837) (lf 116557561364552) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351817) (lf 918833286741590068) (lf 1351817) (lf 1351817)) (node (lf 129206375243971) (lf 139646433280100) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114783927) (lf 7674539165976971395084) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 112163071557696) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 137998642167828) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 589852) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 105559827742784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1130517866820010022) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260743) (lf 891820484667686980) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 963869285364187188) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 918828888695078956) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 8634040113371674230868) (lf 55531042054213) (lf 55531042054213)) (node (lf 110621361574202983892762670) (lf 7453160220494521352200) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385041) (lf 117656804704342) (lf 385041) (lf 385041)) (node (lf 1053937981860438154) (lf 1144013269855141940) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535388872717) (lf 1130496974085505032) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153058959936684220) (lf 7674737324360576057356) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 46732801155093) (lf 83570937364504) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 983112) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 855771896439357472) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 123151745351708) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 8634058116775067467840) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 1103490772168654896) (lf 53332690034775) (lf 53332690034775)) (lf 3211609))) (node (node (node (lf 13221666949) (lf 13690830855) (lf 13221666949) (lf 13221666949)) (node (lf 11611185315) (lf 8634085127377715462188) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 8634058128869695373398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974899) (lf 936849886690279432) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 774702701744455704) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 918834384642572342) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 1103463281961631756) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105537) (lf 6493992585651732906004) (lf 2105537) (lf 2105537))) (node (node (lf 954862087049461892) (lf 8265105198911463276568) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 169328347742228) (lf 14228062292) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211661586583) (lf 1130494776672829472) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331))) (node (node (lf 10477894764999764770828) (lf 117654455762972) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117023) (lf 1144026463994478664) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510223393) (lf 16845832286) (lf 6510223393) (lf 6510223393)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 1106022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 119858847760436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899512329) (lf 1008926170144309338) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 774702706844860440) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 963870382661222454) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 137998105296908) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913))) (node (node (lf 6715326495144419672198) (lf 810742494416699420) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 128657893703776) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839069209) (lf 1130507971080994852) (lf 5839069209) (lf 5839069209)) (node (lf 3211583) (lf 936853188446388286) (lf 3211583) (lf 3211583))) (node (node (lf 10805829783) (lf 810742497637990444) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 1144034160575987784) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 83572212072472) (lf 286725) (lf 286725)) (node (lf 855771900802187414) (lf 819749695013699628) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 106115557105825) (lf 1144037459110920264) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449960523) (lf 1130534361642156102) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268844169) (lf 15704612970) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 139650057355316) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1053962166686498906) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 7010429357724455305228) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 8264952076524132401176) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1008906378800791606) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 1103472078591655956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195149) (lf 891813891356016662) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 819754091852234780) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 17046683748) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868937) (lf 137999715909668) (lf 8120868937) (lf 8120868937)) (node (lf 3440961) (lf 107764488323140) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 864785694508711980) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161584323) (lf 1008918474770874444) (lf 14161584323) (lf 14161584323)) (node (lf 827437) (lf 5903624711100845686792) (lf 827437) (lf 827437))) (node (node (lf 112709673787525) (lf 9060679752) (lf 112709673787525) (lf 112709673787525)) (node (lf 828759099600830600) (lf 954862083760619572) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 1130480481410842632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056427) (lf 828753600296828940) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 10201530392) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430800) (lf 12885721152) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5839151171) (lf 1130494776001740822) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 7305649331493499338784) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462601) (lf 819228) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 918839885153534016) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126020867820241050) (lf 1130507971483648042) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 12214255623) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 954857685714108460) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 1008922871475208276) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718383) (lf 6051252706886319079432) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 1053962168901124186) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1130507969201946632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1720444884563509310) (lf 7305586274501646270484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516071190675) (lf 8633995044390051610648) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1130500273828397082) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211553) (lf 7305703376888051138596) (lf 3211553) (lf 3211553))) (node (node (lf 10404368998033204142090) (lf 1053954470104891420) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 69823350956087) (lf 1008911877701107776) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 138000521216048) (lf 69825364451407) (lf 69825364451407)) (lf 3391835))) (node (node (node (lf 188423) (lf 14228217940) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 1144008871808630828) (lf 12148056197) (lf 12148056197)) (node (lf 117661100425350) (lf 8634085150467459645526) (lf 117661100425350) (lf 117661100425350)) (node (lf 2056437) (lf 7305793433487435923464) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 981868287690506264) (lf 1695919) (lf 1695919)) (node (lf 846773498580123788) (lf 100063611781174) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 1130493675819008012) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 7305703368091958116372) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 981868289704280088) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 128657222615126) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1130511269347491872) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 1053965465221333020) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287656606) (lf 1144030862041055304) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709823778976) (lf 1130514569895690302) (lf 123709823778976) (lf 123709823778976)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 954846693215076376) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 819749698234925100) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545776) (lf 128650914381896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 58830516477995) (lf 138002668699728) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 352267) (lf 17046757502) (lf 352267) (lf 352267)) (node (lf 1515687) (lf 954862082686779444) (lf 1515687) (lf 1515687)) (node (lf 99740291179273090748661770) (lf 1144034160576233562) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 819738701776470040) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1053942375477182518) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1130500273425743892) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 7305793441184017317910) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768329) (lf 981883680853491740) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107859607) (lf 15704457322) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510157849) (lf 134702523793446) (lf 6510157849) (lf 6510157849)) (node (lf 3195205) (lf 114361558089808) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 1053936880133685292) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 94564711465004) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235342531) (lf 1144026463994675276) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324303) (lf 7674512142180183867400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918813498284261508) (lf 1008922873824018516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 10994736874783114616842) (lf 963869283015376948) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8634058124478159274122) (lf 1130485978969063432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056381) (lf 855785093665898508) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 864774699392434200) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 13690830920) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 1130507970141470742) (lf 14698586323) (lf 14698586323)) (node (lf 3326231) (lf 882806692772347936) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349897) (lf 954868679756480540) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 954868680830386240) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 1130517867088445482) (lf 15101305051) (lf 15101305051)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 963870384875814966) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 1053958868151599188) (lf 116561454579844) (lf 116561454579844)) (node (lf 2105583) (lf 7674566185375712411656) (lf 2105583) (lf 2105583))) (node (node (lf 1187975) (lf 123153356161031) (lf 1187975) (lf 1187975)) (node (lf 3288703013) (lf 123157516910646) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 1130512367248523272) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153061709118619838) (lf 7674539170375017906196) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 117108257235077) (lf 8043735262827291246616) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 13691191372) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1130511268944838682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 119857371897994) (lf 1008922871206674460) (lf 119857371897994) (lf 119857371897994)) (node (lf 11732696719620923834398) (lf 963882476215304264) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 134703463465030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3318163))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1144008871808794668) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 117655798054998) (lf 4899528773) (lf 4899528773)) (node (lf 2056439) (lf 7674737322161552801800) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 6641602569237720039448) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 918834387595395126) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 134702523580428) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 936849887495585812) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 1008889887468552216) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 14630551642) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167561) (lf 137999447474208) (lf 5839167561) (lf 5839167561)) (node (lf 3391797) (lf 7231979457584931782704) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 139646433263644) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1053959967663112264) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 1103490773510832196) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 229387) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 112161729380396) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 1126030764498763978) (lf 5682227753418909384712) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1400971) (lf 1053947873035026439) (lf 1400971) (lf 1400971)) (node (lf 1450149) (lf 98964100153396) (lf 1450149) (lf 1450149)) (node (lf 120410416455883) (lf 1144037459110953056) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798647) (lf 828747003226963980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 10201137176) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 1144014369366786102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 1130512368053829652) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687))) (node (node (lf 2214797333) (lf 100062269456412) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 954868679756546112) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900401952093700120) (lf 1103490771497566246) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3162439) (lf 7674737351848366751806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 12080734260) (lf 1597603) (lf 1597603)) (node (lf 1008911880453030032) (lf 1144008871808401452) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1613893) (lf 1144026463994839116) (lf 1613893) (lf 1613893)) (node (lf 13503516619794991923246) (lf 828744803935240200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 1008923970718318603) (lf 139275) (lf 139275)) (node (lf 129204361715875) (lf 1008905280631341108) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 1103472077786349576) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007261) (lf 101164465766412) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 1008889885857742872) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 15033172040) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 1130514567211335702) (lf 14430134467) (lf 14430134467)) (node (lf 3277083) (lf 101165807943712) (lf 3277083) (lf 3277083))) (node (node (lf 828746454143238280) (lf 105561169854492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 8043744292016778559552) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 138001058758704) (lf 15101305037) (lf 15101305037)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 1105992) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 8634058105779951190060) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 9371999948313946046548) (lf 56630687883331) (lf 56630687883331)) (node (lf 2105553) (lf 855785093397463048) (lf 2105553) (lf 2105553))) (node (node (lf 1302667) (lf 128649974824967) (lf 1302667) (lf 1302667)) (node (lf 103915460059301) (lf 139650191573046) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 134699301978120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249067233) (lf 7305631310497920057364) (lf 17249067233) (lf 17249067233))) (node (node (lf 954846693886673028) (lf 954846691940007960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054807) (lf 137999044821018) (lf 6376054807) (lf 6376054807)) (node (lf 3326247) (lf 882806693175001126) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 1144030862041055260) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 112157031759944) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338129) (lf 134704134553680) (lf 6510338129) (lf 6510338129)) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 15033524320) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 12080185396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528713) (lf 1053959968602800214) (lf 4899528713) (lf 4899528713)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 7527046284777389129752) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 954863184614424630) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 1130512367516958732) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 7674737328758622568468) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 1053925882802782232) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 139652607492186) (lf 1499191) (lf 1499191)) (node (lf 8120967255) (lf 1130500274499485732) (lf 8120967255) (lf 8120967255)) (node (lf 3359031) (lf 882809992917844030) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 7084360466799689891884) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 119853613269064) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1103496271069052996) (lf 15772442787) (lf 15772442787)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 119856096296988) (lf 1138821) (lf 1138821)) (node (lf 106113677910169) (lf 11543560236) (lf 106113677910169) (lf 106113677910169)) (node (lf 5570650179) (lf 963882478497087564) (lf 5570650179) (lf 5570650179)) (node (lf 876645) (lf 7453115184498247565320) (lf 876645) (lf 876645))) (node (node (lf 80999653353768227677749252) (lf 117656804573256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 918833288083767348) (lf 12416589961) (lf 12416589961)) (node (lf 129207314784459) (lf 128650914381924) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577650871) (lf 828750301761896460) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 119856968712216) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 7305703371390492999706) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 13690830876) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 1053947873035092032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275530) (lf 137999850127398) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293511) (lf 936857580453101638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 1008905281637974068) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 8633995055385167888428) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 963886876543598676) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718443) (lf 7674521149379438624776) (lf 17114718443) (lf 17114718443))) (node (node (lf 647185) (lf 117656804851798) (lf 647185) (lf 647185)) (node (lf 1053936882281627786) (lf 1053941276905127988) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436448781) (lf 1103478674856214536) (lf 5436448781) (lf 5436448781)) (node (lf 2089087) (lf 891789698342109196) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 1143997876692123672) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581233) (lf 17046683720) (lf 1581233) (lf 1581233)) (node (lf 1744981) (lf 1130491477735243802) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 7674728328156437577760) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 128649974579228) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 981890279936835648) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1130512369932877872) (lf 69825498701915) (lf 69825498701915)) (lf 3227993))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 13221798021) (lf 13221798021)) (node (lf 12148056227) (lf 1008900882584829996) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 981902374564741206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 101164197330952) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 810731499300290584) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 954863182198407222) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 17248821441) (lf 828752501322055700) (lf 17248821441) (lf 17248821441))) (node (node (lf 954862087250813060) (lf 963853889852588056) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1130496975696117792) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260715) (lf 101166210596902) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635340) (lf 117655797940252) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551833775) (lf 963886874261880904) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457250336) (lf 134706147819630) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3309935))) (node (node (node (lf 9740205143286557491204) (lf 835595) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 123157382692916) (lf 11879637157) (lf 11879637157)) (node (lf 5436416009) (lf 1008926171352268890) (lf 5436416009) (lf 5436416009)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 98966247473176) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 9371909859828724056118) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130534357749841932) (lf 16040714439) (lf 16040714439)) (node (lf 3260681) (lf 7305649325995941199894) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 954857684640038940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437260579116744491030) (lf 15033368672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120885273) (lf 1130511269615927332) (lf 8120885273) (lf 8120885273)) (node (lf 3244351) (lf 104465953439806) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 8633886968994110799916) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 123152013983816) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603336999258325028) (lf 1130514570432561222) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p40332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8fc177808f05861a9482a83e507de0c7c3b186e30eb20aaa838d0710e9941ee0f78166a0ab1cc437b82dd1b920b646d9823f05de0ddc83d9054a14f0a646f04fed863e3fb413850a58fea1d32398c73101ae4292398ccff0dee42848478d7101de022c35787311b660ba485282050406384c69e8d5903ae42a40c790a6a153019c820905b210a032c17b827f1b41429637b90a1060e1a9485250a7852a336a852d04b07d1428e3fb87328e6333fc37b90a1211e35c4077905b060e022c16186a90d4e1a9416982c11b1200cc01b8047210635640eb809f0e0a1b8c39890a307d2039410284af1c2634f4706811d0b3a0712851c6f72096428635786a7213f0b9c1758097061a426a84ec2eb2137090c160509989621aa43538ff30992131c7038dfd1c22106423690951c25425e3fa8796a12b138c03581f301961c4438a86e30dd61eb43cd85070b7a1162849c0cb0e6642463fb8712a11f07fc3528307211b10041f446f78dee3782845c7450435421608e8067210940de35786ab0d4a40da822d04503ae024c67f50818d5e1aac35283e507da0c1c20a503d8cf619bc0378071074240f237bd02f1b661a9484090791ae21bdc6e483fd07ca0ddc1c6838b1a7a3684033823f05ee0a4c14f82711b12336c3a6804101ea063c844c6e30df201e283cc6a503fe0ffc1f446f7a05e36cc37b82c51b120b1c67f805701260bbc3548d7120b60a6466d80ad01a240ec0e78377071a0e2c6ac8d3d1b42047411f9078a10f047406590858e221c4c38a86e30dce1bac3a287330e52086c0e285bd02d1420e101902ca1031bdc8178db301a603641838dc9058a0b1c6c48cff20ff015c056507d824a05f283dc06904e21d3437186f901ee416c83c818f000a01e283cc069031e059c13890778e561f743a9507582ce01e4839c72520e31fd437c50658fee1c7a37bc6a90dee286a830c33f08291bde8178db30d4a1bdc512504b87fa3782817c6a71303025c83246f79c26023c81783ef0dee01bc4c090610d4a410482583ed06ee0e341cb8da100d208fc17b82710ea21bac38a80cb01d641c42008d7101de03f467f8e11012641440748d5909ea1674706507181d601bc35786ab1b92105407880f719fe336c837c04d20d7068c044504ba0821aa435380d901ce0bb4188830720a236846e48d5900d2413c2ce904b01e241ac706506d898e12aa817d02f0ded41ae2558e11098e33fa37bc6f71c2540ce8358117023a40ca37bc9810dee167482f8d58a0d7019c35283e507d20ddc176831102da3684396823f04e2295637887548def171437b86a90d4e19e43378e0d1fe615ac30f8a5493031aa435386790cde034406b8205040607fc7098d591ae217142ce90451c1a3fcc2b58980a0d33fcc2b550678eaa032c3788718a05f1a9481783e4a0a31aa48285065861a0af2830d05b1ae241846ac81ef1a7a3784831c6a5071a0ffc1f2506183ca417e354905d812a073a82dc1e50d52079c0f48d591a7a416604a9050a0af08fc1385055a05e34f2829c6a9039d414609681d2a09f0c7c0658763209b1fd4388504b8d521a9c07f831f0ec61b8c38880cb09c2138c81f5049863e1d8c37187110196411e8208e12a08b07540eb8d1f19fe410e02a80aca0831aa435384ef09d640fe7038ff31c1940f635280dd01be0fb281dc6a52073034406983eca06f034c0859035882a0fa2819cd59205b1aa47d3c09503a5299e3458fa68def1a941e28a6714ca1a2c36287fb0dee1fa4816503187163782817c38d1bc140b63528a6707cf1a2c35143e587ce038c1f2502b8d4e1a9418a864d01ca0fa2125c24b049a1a0a814c0870371409e0bb83a0a04b1a2c363502386b640863f5876f8ff21dba80cc6872031407e37187ad0a1140760888232a037140c32d501986920dba80bc13706b54056330835aa027091401c50118d2a1b1a3bbc7fd0eed1dc610983f68deb1dc41fb86f50f0d403e1a3835aa01b16cc35e47c58a32196a39dc7c50ffa1cea805c51b0bdd402637a877b0705401e39f90058fde1dc2197c343065e03a2801c033006a17e2800c30d057114ae291852b0882006c3c687f50dc13ffe2d9849f09a90e0634a83c707013ff6010803508953fee12182d705713fde35986bb0b6a3fda7fcc6b30d7616dc7fbc231045e07fc2074ff586ca04a40aa4fc388563f0a7f9c09909f610ac2574ff1833a04940aa4fef86463fb63a68feb8fea1d8a7f4c6a50db23f9e1df86bc9fcb0354072822e9fc701cc2324fe180da04240d480889fbf1e747eec7dd0e55091e06d80e10071091612282470d05158e2b18fdb80e613ec232446380e613ec2314fd9821207f40d1822c9faf16dc26c4fd58ce219f42b24fd389c2142a7e8c5bf0bbd3f3e08481fd034608ba1b4c1ab06d2057a3e4c7f50f913f360ce8fcb824a055a11bc5b709b908c611b80d104613f2607182329f8f1a943538b909f8b1fd43d64fc3813213ec2534fbd8cde15947de45698ad219cc2b14fc18bc6178435e4fbf99a2167466c4fbd8d4e2d9a7ddcfb90ac53ec604c84251f613ee627b8fb780e6108c2324fb580da13dc2324fb380da04340444fb1898613d42534faf89ee118a7d6c24905711f5e3fc87d69f5719e43358fa98b6e1af27d3c6a30d8a1fa47d2c7fd0ff53e8e298853300713e86124830b04f9) (ReplayFast.packedGroup 6 0x19bc1f483ed075a0ddc1d0827120a21d446a390af8dd61c5485780caa207024c35786ab0d4e1a9433d866f061a0af416c83e907da0b041d680230052411c1d0841520d60a9a880c60108b543fe353808d011e351c6d1902d061a43f601982c0a1f743dc17f806901961c54375875121e643bc87ccdb720630a6c1529030a1e701a4353827120ae08e46d1830d058143be352837721f20f9252bc6f721ee03146c682ff00d24284676902f0116368c87790fb21e6295c06550fb847e022c17f80690d521a9c38987150dce1bac3ad875104e618046df8ff31b82183415682cb1aee0a6c6db50efa1de1a941f28ced01de358487cc3ff1b6d43be0628d8d214240bc6d1823f19da1bdc87b82ff00d20ddc13887510dd61c5487790f3811607940ff80cb01de3582877d0ef1b8a3634850902f1b4608fc17f806906ee09c43a886eb0e2a1d3c37387a519da022c87b867b0cde295c06580ef01da358466090f3054a0e8287bc6a90d4e13b427890f59b823fcc6df50f3a0a2351c03790a1205e368c676808b0cf219bc0888dc709e6032c0768cc1034643c47ec83d501d200b4018817f1f6a1582878c4f309ea13dc6e08dbf0c1a10742ce8492a1df3634850902f1b4608fc17f806906ee09c43a886eb0e2a33b404580f309ce032c0f28a5794ae430e8288d47215f07cc6e35051812a414252bc1e51067417c86140c58d4a0c4406281e507da0e5c0f2905f219120b6355865a818b1bdc8578a57214240bc18880710d4a03140ff907907d20fb41cb8db719e20fbc163800b09be139c279882d01d20444707482d8d4e1a94419882f0c5a20b2062c6af0d561a94062841507ca0e5c6db82fb011e33c416380f11bba34b4279806721db032c38886e30ec60c8a062c2fb011e428481783110d4a0a041c5828d07ca0fb41f78205018a40c40058ce519c2339c85b8ca6a06335846bb8cc1216e34aa005c08f058e03c400540c58d521a9c06284ed09e613c481890eb9fe63812857ca57214240bc18886f70d4a36941c590af07d943a63948166a1cf13cc6d850e5822e04748418d44a1c701e40028166a1c3027c18f90df8e0e43763fb8764a1b7026486cc4f501d1435e86980caa19f433c06550d58fce1ca2869c72921a31f9c38a50cf8e2e43367ee816694af0a1452b50cb8de21daa864d0c71aae07dc69050c783de07cc69d50c58012116a005c2f50d521a9c18f904f0ec6002c033806b0dc634a469a87591fe60ab43068d36a17b02340478d44a15303fc07b8cd494af0c44049873100e21bdc35786a50cf619e417190a914ae0fa41f683ef07160e5c82380e920be42ec09a90bd1b4a34b46db8d4b05f607bc04684df012619e433b8067209e03fc07b8dd9198a013427a84f70162091c2678434a17f42fc86082c52187351c0f78d2aa18335140f78d28a17f34940f78d40a17b36dc85cd0b91af542ee0499042a1730b146d250878fea1c9252bc6af0622024c39882e30dee03440f28205040607fc857808f05f6295c6bb8d251a82356c6c380fb09e642e4843818f1af60a3465c50b98126075405680551a11295e37b831101261cc485782fb011e07fc10281e514ae35846958dc709e642dc85c8cc0a10f019c84350b9851a36da85bc067008203d40c790b580f242c6065904da09a1be252bc6f70622024c39890a9215e08f40ff8203040a079407286af05c601c41628a57071609f252bd0b101261aa435380b901f603fc52b8d6d20da35aa859c55b02d942c617d808f21621d8c37187111a5a377403384f3019542c617d8322a15f07fc101820503ca368c6a28d291b62357c17a808d00ce13cc07d80cb0e221b8c3b18da505ea1a941c590ad87ca0fbc19350ab8fba1cda52bc2fb011e1aa435384ed0c1a295c156875b0dce1c4c06580fb1a7e16746b750a98d5e0c4435586a504f20f941f681ff051e1052823c6af0d561a940688103206935fe6bf8cb908e23602818c2fb011e37046c18d6b1c160b1407d84f3209d1cc635390aa8def1abc35386f70e62024c8189047062242a417190ab84920b02854d0471bc2429e35283fd20b70e2c1f25047a06236246d0823b00d21bdc16186af0d4a411c05d80c703ca416c6b8908f1b920b8c18683ed07d2412e1bb83ef1fd9411e6d090471b92429c37b873105aa36cc17b808f00d21a94709904101961c54375875120ae0ddc82550a78dee411c6e4908f1ae21a9407a8cdb214e0814854904ba0960f92854c67b0cde0a7c1d050a7860e1a9419883e8a08f40c46c48da104761cc404986f705861abc353831905c60c341608033210635640469047206603ec6b890791bc141562b0817ea0670bc403486a50196413c38a83ef0dd60f943a8837704e140c639886f705861a9416c82dd1b66372404782ef2066079410281ff1c2634f46b8904100ce03ec06587150dd61d448188da1209e412682b83ef06ee0f92818d03303ca1cc437b82d91b66023c16e8dc905de384c82082051a7a019c0ff8d7101f6032c38886e30ec60b0c18f86a507de40c41f250338e621bdc16e8dc905b236cc177808f05861a9482f8d5920660c441f683e9072e0fbc69e828300ce07bc66d80f7209140ce82f8d590e621bdc16c8db31bc241546b883ff20c634f40f790330aae384a82ac7310dee0b746e490a719b603dc16c8db31b42)) (q (ReplayFast.packedGroup 6 0x1bdc30086ed0d560b1c5188cf697f30ddc82b48c58d521a9c6a18d530c023fcc6a846f3943e081482890bd11ae1bb406286f70d5613b430688c51a8601a43008d5117f20b0c16282c71a82338c14e8057196203dc32d809300de041c27b8fb908ca02c46a784170962010c247847d0f5601f4379870297f308fc034906e918b1bdc50f860d040a414485e88d70dda031487c8d9f09da0bd435686ab0d521a9c33c866703e6167432d8c8117f223146cc8fb91b2a10f462048c58d521a9c5fc88c5083a115424987a50dce1c4c3e580cb0b9a03ec07b85d51aba3f3c65d51158eb20aba87cc6f7143e081482890bd0dda0b2411f80690c1a41be17a86a5206b0ab43ac875b0dc61b9c3b1874f20ae0ddc1f283ef064131062a48c40943f081482890bd11ae1bdc37682f5018a1aa435386a51b16351403486011b563fcc8378dad1b6213b40f9859d01961c4438987150dc61b9c37587630e661e943a88a1f206a09c4856c377215940d616186a70d5218046d58ff31b5a13b435586a5002a006411d81c5092612346ba862d013a232c675865b020e41fa50fc06909da0bd487648d7840a414437b86ed05ea031435486a7143e3fcc46b8c871b1636c46a28dad09e6024483780691b621a940f990350196413c38a83ef0dd60f943a8837704e941be03780eb01f603dc0788d5f197a41bc6755035840a36c42ce81f3012201a41619035019603ac07b80f1197a444467550358586024403486a50e261c5437386eb0e661e943a8827504e60ddc00a801920760fb40e2848d01b212c404e80b319d5321e3538097061a0af487c90a1040a01bc35786ab0d4a0134080829d054a022417181a3061a40d246bc205143e414437b86ed05ea031446b90550c1a44146a18c871b3d44160478069047e20cc881c2ad0e9e43463fb875a990f1bdc06286ed143e081446b90550c1a1aa4353859d190d415604782050d4e1aa47f9905100de354c6cd8e0b03e608fc279903301d603ec07b80f11ad633448378cf89fdf01340444b89a1a21d4246bd05105ea2e24276860d0c6e1f6c375875111ae367c034883291af1aa435388d7190e20cc2ce8d4297130b1c16282c3011e1a9c3548ff320a20bd467c8d531b36360c70580691066015c27981f30ea21bac38a80cb01fe3824534c09314a7041c0564a1f8dda44141648a1e946340c432d4a1f8d56196c8828a1f1462031483686f70dda40c435782a905c60bd4353829d14a618345c44a539b36334441980f71fdd28c688280c520da081482886f70dda0bd48508a3114d2294c1638a1e94a7023c6748ce319ca20cc07d81e720cd28c610286ed0dee294c5188a6989e613c47024a5380de19e433780eb01ee03c465381a30112008482a4a31a142441406286ed0dee41b4102905105ea19e43379103058e28c42b08a690af6294a881c08f19d2338c67e910310654416062906d0dee1bb417a911521f2362c6d58cbd09e203dc8828ceb08ee443a88dc1e703ae032c05091178e221fd43825105a22e445406290f9197a36ac049910508ea11c46d78da9020e133c88cc0590161445e88a80c521f232f46d590a108ee441287cc6a7012e0c3415e90f921414456102806f0d5e1aac35386a5222a025c18682bd05820fa41f690a100460e3408080890346105288ac0c520da1bdc37682f50d5e362c416810d053a0b8c6ba823b04e61d343718763222233ac889c0f1059a0c8a888c093009a02b2887c03d218a01f413986f900321b8c3cb845aa06313d4818510d89da13c46ff510b8f42442606586f30e3543163a687550dc61bc437c879f2189441606290f920da1bdc37682f51b1636ac65e84f101ee20b488280e7206236b420e845b0f2e1e7c37186f10df21d5403e800704e5441610290511a8a42f435283ed06ee09d46d891038ea207cc87fc6eb21f71c5406550f98126081435386a5061a0af41f682d9071a0a9a879c0cb0e221c5437186eb0df21e6c862d0c500f943c63f3879aa1df0c346d25081a1960c8a836c06900d63662831c2390581295e6b790631bb920ce11f82728ddb031437b8d8d14ae20cc05b80eb0dda01bc10291031b4643bc02682a520da371407e906b1ac141b6026823f040a41446a3809305fe42043a786e720da371a840c20500de0bfc879837720d64202877cd8d040a440c6d1823f20a2351c07580b705fe01a435486a7198203d407c8d611b8a418c1538dc700ae41b4373874f04e618046df8ff31f7237046dd860d0b3a11f45fc506d812643dc3ad87a521e240c46e0860d0b3a0ab424882c3096202c2818c0930d521a9c83646ed906603ac05d8a570dee03146c682ff00d234ac81891031b4608fc87c8cc101ea358482f90ef1a8e09c408e87530dda1cac0b381871b6e0ffc11650f9854a36da818c833017602dc37b90f7018a363417f81ff2062430e35786ab0d4a19ec33783a1082a0f92857c41d0ab61182419c6f721ee03146c682ff10660794102820303fe351c04690f89067295c04980c51b1a1bdc87f91031b46441406f80e7215e20cc87d50af847e43dc17f80690d521a9c8288d47215e09cc3008dbf1fe6430c6e080cb0c1a1c4c37387a51b8e16742499107882e1192857d0511a8e43dc17f8069215e1d42882c0c51b1a1bdc52b91031b4608fc04990ff21ee0bfc03486a50cf6) (q (ReplayFast.packedGroup 6 0x1a417a8da51ba2352c11f84f10c0207bc139800b0ea233c437590310e2a376407f80ca98e71b9c82a8dd48dcf0a6c3734c4181321aa435386a5061a0b0401b84af01ca25de1f487db875a0fb2373d0550de61bdc37682f50d521a9c15286e71fe634dc6c18cd1047603dc02087db064601a435287630ece1b8c375874d0dfa09c403c8377031e0f941ff8d6a8fb70b0c162902f1b591b9e15290550dee1bb417a86ab0dce360c6c08c4109e2180432d8cb91b0201a435490311f62339c6bf910e8dcf1bdc376905500d20bd4062823b0dce334446b910d1bfe03dc139847721891b9e37b86ed0de641543ed86e70d5625dc300865b0a0613d489182cd190125de3768c41047601a437b82f504e61d3437186f912ee333c020819300f1310607b80f1215240c465349778dee13c43a686e30e0a026437686a90d4e3104416903109ea3ec465384ab1996022c166804912ed31063a686e30e0a1be404c86a90d4e0104862807908ea11c40c78c411ada37e483c842501ce12ba620c0990d521a9c81884f51f6233d4255808b059a25de25880a28fb701a417a86a91a6e34946578d35047603dc278860104e6431423a84711a723ec469846e7a0aa1bcc37b86ed05ea031435486a70d4a19ec337897707ca0e843ed86e71a4e34dc7f9829b1a6a349430082c522091b9e06286ed0de641544bb87db011e19bc33d86a507ca0e841bb86f700ce31cc62080c50cde1a9c35486f70dda4154352897707ca0ddc33d86f307421f6c0338c731fe60aa404782f5047e415c3a786e70eb60ab41629121054a0a6c0ff8d811972417c27880f7217e42b2639c08f05ea366c11f90570e9e1b9c3ad82ad058a0a6c6c147db8dee1a9c35290ef0fb636b46cd8097061a0af41608a1f07d20b0c11c8d6b03ca080c07d912e8fb7019c35283e506ee1bdc17a86a90d4e3fcc639830d1b1636ac278860104ea1d4437587db0c6d31ce35386a91fe6026435286790cde0fa407284af0ad600dc1608c731b1543be35486a70d4a34dc6948099061a0b041f4803701ca12ba4bbd0550de6031435486a70d4a449c4bb8d371a5202648774977a24e415437986ed018a1bdc35486a70d4a44cc04c89771b1643be18682c1143e00dc86184af075a2c5607283ec92ef19ec3378977074243bc89a49778d4e1aa47f9809900ce0bd489683ad07fe44d4073830d095e36ac6af8035082e13c430080fb03d2420c58a897702ca11843cd90bd21fd44d635386a91fe6026435286790cde0fb407284af0ad600dc1608c739b5636c4300855b18e544ce3538dad1b36025c18682bd0582287c1618033047235ac84180fb03d244be6a9808d206613cc7055127a0aa449c6ea80c50de6449c8618a1f01ce03641f786f70dda1aa435384af006a420c35386a91fe60aa4355865b0a0640c4864912f22463814279800aa25f0aa4278800b19e1449e1ff9120a2471aa435380991fe612ac67b84c71c01448604790550de61bdc37682f5018a1aa435391211b36349c6ae8ff320de13c46cc51218dda0a94860829b011e415437986f705ea1aa43539049058a34946c1912f1fe607a46c084f12159430607d80f7196941563769121224603ec07b905507fe449a82ad055218208fc37b860d00d2024437682f50d4a0f941bb90570e9e1b9c3ad913185920ab2891c6f721821834891912120aa13b404886ed05ea42b40f281ef20920b1414d905f1a8144be14d8d5aa09308fc03486a5055a1d643ad86e30dce1d8c3a79049063d44b635283b907620f92856c06905ea1a9406587110e2a1b8c37587630ea242b482b512ba0421a8a860d12322421bdc27680910dda0bd4860902f2256357c89682a5197944b60f490b7053635d2895d1210d4a07fc83c83ff01a60f941d8822ca253080c82f50c1a242415403486f709da024437986ed05ea1abc161912905c60a6465e80f721da079482f90c0a253428404982c32246448482a86f709da024437986ed018a1a9c18682c1143e00cc11c9083224a40cc07d80f7224f0a9465a512583d207bc69f5123a242415437b84ed01221bcc37680c50d4e448c6948097061a0af41608a1f058600cc11c8d23210603ec69081e72065448e04882f50c1a08fc152829b195e349407b82c5055a1d6c86e8322a2431bcc69680c50de6430c50f830d0cde07fc37b86a90d4e19e46d2860d20be352c6ee859d0aca155c62e511f858a339a7f0c04f1fc1415606290551b21447601f8078a22b07bc82f8d42a0ab1bdc06286ed0de641546c5860d0d5e1a9c14d82e31ae60b145105023a0461a8a87cc2f520df07a4152829b197642dc6b950559a4e019c276809105ea1a9c04b830d057a0b0416180332106350c0f78a1f1aba321e07d90ec943f1a9433d866f03fe41e41d083ec8de7031464386f291af366c3008dfe8de7081482886f70dda0bd406286ab0d521a9c85e8a1f0de6235c6cd8099206a196c81884f51f6233a42558d95058e0124258832321be028a383c7f70e0d310606286ed188240d607f80f11b3a40c46744c418dee031437682f518820c8c3b186e3222931061628d730536364246bc6f7018a081482888d70de6287c85e86ed0d521a9c6208ff320aa0b146c1829b1ba9310637b8601047e01a437682f50d4a37fc620903519031bdc352862d105a40c48508a249883) (ReplayFast.packedGroup 6 0xb0412182eb1797040c1164bbd80d21a9c82b827120c635124bbc3210eca351c6a686a707e22ca244cc32112ee22640fe8d3e92ef350c6a6867b0cde1a9c69083a506f62b4a44cc1e51a8601a43b28d4706423534179831b0d521a9435383f101f622645de8bcb209e171c6ab43218eca002c8158765063625dc6a383211a860bc403487a92142024c00591350d5e1a9435586a707de447c81e9047082a07fc1f680e906ee13f427c8d531aaa024407f9049063e35143b382c10fce08e43a8827086431ea48508093226a1abc398832121070a041714977a26a19ec33786a7012a41448ac8203210625dc01983a105820c846db514187fa352a3b2c31b0d4e0cd4510431b8d4a0c6c3b291352282080c8af51418eca0c6c6a5908f1a7e44d4353912d053e449c8b289248ecb0c6c3b29152a2530f1c569488184fe0e723b2cfc70cf619bc35390510eca0e7c569833f228a2ca23b2d0511f8e19ec33786a7050e0e945698765067e2ca23b2c2c322aa0f1c6d38d9305ee450218dcfc70cf619bc35391290eca41448b4831b1b72451c4408b28a28f1abc355914886371a9c44386af0d521aac18d914d16510c6e8b490511f8e19ec33786a7063622061e3914715a50c6e18e831b0586455482886a7110a22046978da722ba0b146c98d7d047e0a6489f82b1198e344c3ae913b03161f9c37e8078a2d341447e386af0cf619bc35586a7081e0e7c5948ad3228b0f1c6e547659a96351c8948d4d1f8e45143b28d41058a35141878d5922cf1b046ab515b8a2a196a3b2d1291a8e1a9c44382c305020a6465880f722b6350c6a68d4705e61a9c44288811f8e1d946a2514585e61a9c442888711023f1c16182bd1a8a0b148a28d4119620a0407b8d430ecb08fc158875d0eb61f9c3fb87510eca415c1e38326a2530b0c353902f226a44a46a28d4b225a41e48939145124a34fc8b2cd21031e32c28b1c20507414586352915f867e0fa28aec281050e35f41628db8a2830ddc8ac82c322aa369c04790511a5e372c8a082c5059636e414f8cc720be03940f281fb1bd6359485b84eb09de13948918de6a2ab02543539154a283372c04a82c30d4e35f41498db9228233cc1638da722b7090c15f51598d4a44d48abc20307d9455615f82bd0066038c81646e3a0ae1b8c3a651538542352a8a8c29b1a95453e19f8410a29b10440e7c1fb039d452e19f840ea293450c2084ae58b262b928a3c28f0749451614f82991a8e0b146a0514383f6417a828c20120a1450604a86a9039e07440688021015944fe04a913d8d5244e289dc0950d5200fc6899139824e074289bc0950406073a89ac315225f0c1c0055025820642ea3fdc7fd0ff6409238fc71f0fee1bea890cd450c1a354a81bc0d1021240da7dfcfbf19611ea689083190d5e1a94355800b062a1ea41f283ed03fe10523d4d02f22420c8418c800b062a40f433d866f0d4a1a9c1bb83a1040a0fa41f787a9219313fc32647a9a0a242f4872906d219203ac05f80f101fe44bc89980db09fa13e48548d9d19f635547078e091c02415c02680b1083a16743aa84b10f9e1ea424651338d4a1a9c326512f99d636bc049911589f203a2872c2ef05e2362a864d06d20a20c7c3b387e70ea2432487290571b2143968368d8b04e208ec14e8d74a1930c7c3b387e70ea21bf483690bd2192415c1388cbd1b56001c03e865108ea36ba864d06d1a86366486486511b39432627190ed03e6367a190c31900160c5435786a50d561a9c81583ef082a07fc1f68377072e193432884ff050a0a44854832106521d9c3f386e90e5242cc17790c8a167019c6d88dab21ca07dc85950c980ce0c5435286a70c9a13fc27e808f222a43240fb90831c0a33646c38e0b022e08f4020841d00350c868548d2905de0c8469c8d350ece3494657847500d61f9c02086fd00f91bb627784eb0dd9449e3528205071a0fb2892c1012221410e06880d720854486887911f862a1a943538977223b039432649778d4a25da882c06f040a441288ac6a50d4e193426f904ea21f0c640055105871a05f287cd1251a42079c69150cda19a01a438b8753019618cc13b5091819642443ad4ce799ce447c67550ef831e01e2861c6a90d4e36b47f98daaa067025c18686a7057a0b041618239206542fe35486a70956448c258803d014142b6065906f9712415a82ac7e70ea134366948d0d197a40d60c5816699eb03dc0788ca699cf0b341638d7499031d24639c7e70df93106034911c8de718346cd46f18d521a9c27684f10ddb366c7f98d988dd7019c06590d302d9002e06286f70d521a9c35286ed05ea1bcc82a800b1b36349c81a80991fe6019c6cc84f10de231046c5808f18e60f941bb8c811aba41e407384af006a420c6a181ef023a032c38a86eb0e5205b42ad8d9e9903023c27890f898e7002c06290551b361bdc37686f30de231046c5808f0d4e1aa47f98d9909e2349c17a83ff20de3572378c6a70d523fcc6cc84f11a4e019c81a82f50d4a19ec33783a121860f940ff8a1f07de0c3488a8d8b011e1b9e06587110dc71b8c3b1832680171bcc37b86ed05ea031435486a70d4a19ec33780690dce0e8486183e5143e0364073830d18e63fcc2578035082e1094841800b1a6a34c469484f10c0220cc3aa86f10f3e11bc22d400ba17a1a9c3548ff307de)))) (q (q (ReplayFast.packedGroup 6 0x3748c8519580ca0be46b1919381ea032a8c0c3f1064d45f6257803503a135fe1bb906301c603748be91811afe4646120827c9aff039406b806500ea1aa43538d831fe612bc6c08417084a156c6bf84589aeb45646d282811ae94606101837722fa46348ac9181231f0a3c6d2518d81ca038c06e80d70d521a9c8bc8de6a303023c83181fb03ca0be485b828f1ac545f68ac9063037a073c0fd820303ca02448be860d1b4e357c1808da5050242dc6ba517d86ee45f48c051859b120a046f0518181ca038c06e86a50d4e09f432682411b1145f6048915920c607ec10181e501ca038c35286a70c9a37b46b88db305f242da831c26d037a073c8288d2722b234a4831837722fa34dc306884d1a7945f607280e301ba035c35486a722f312bc01b827ca27311c422d5063a0a234ec8ba82031a5e09b469391591a520be40fd8d2301ea0794032808f01961c5c3ee8781109a34f436083d107e234b41438d2a90a7176c286484d81ca038c899426d83f6080c82881e501c6019442991391a4634bc69d80f505fa45d4136917901961c543f3875101c6035c353905704e2418c694426da0a2080c89c8d2f05fa07ec69180f510a619ec337826d074a019435786ab082234ac1f8884d22f944e60fd8075230244e407a90c11ac144e642981fb20a2079406b86a9230a0bf483a9053031e44e468250e381c6035c353905704e2418c6af507580ca438c3e7875504e200540039074a303214c0fd81e501c6035c03286a7230a0bf48c691811ade063c87187cf0eaa415c13890631b61438e03287010e5a438a8c6d18505fa214c0fd81e501c6019407a80ed19ca44fc8b38d051abe062c08c905720ee059a8c0d18505fa214c0f280e501c6019435286a723021f7438b875304e20044065918b8c9a46262799040a30346144299051040619ec337826d074a46048c4918a97132e2413a518b8d4a2b5a8c4c1fb01ca038c35286a70d82461e3268d70a30b214c10181fb03ca035c03286a92276359407a818f227b01e437c87f50e4a44f28c1c6a915994606395917aa2ff357c8a98d5aa2f7079406b80650d52063c89ec167022e0742429d13d03f6080c82880650d5e1aac6918d2f01ea0bf48bd841122de0fc4429917da0a207ec69182031a5e0fc469d917503ca1b9a844d0890e2145ee8288d3b22ea080c69782fd03f6348c07a81e500ca038c8bc80cb0e221fd437c913f1a0200fc0ca8078a2f3023c0458d2922ef459c67051758d521a9c27584ef1a6e3fcc69a513d83f6080c07180d700ca1aa4353837b2276359407a818f00f21be43fa87110e4a44f417b8da722e70b0401981d0a27b080c0fd8d65031e03d46f581e500ca1aa4353913d1a2604640b4855b1bca3fcc6f3809122e313ac065513d81ae44f28b7cdb906f634aa8b6c71905561d863e78760a2d708141ce51698d4e35dc6d1909b812e426a8a9c24322a51e463f38790a20b049488247a18f061e828b3c0930d4e0b5415e5165a22e032a8afc71301953f16065850d1f8a1c428aec0f52286357282dc6a520b5456604b8b1899e3075c8248cf0a2a71a9c04b82d3057d414e0c590529a1300f401f8d0919be4124687514d98e61c228a4c11d02cd451e2de8c96a28b0c1c1f45129811e0aaa88fc6af0d4e0bac174830305812c663538b18a213133c707510380ca03d40f4821902ce420e86a8748a0a70654691504d8f6a1e0c38750498126041416e907ea08f423c6a34feb845217ba681c7650f0d321e88487b49633092418582c096132c2409c813d13a52c264aa813f11d52c063b0801b0f9e1bba560cd3b0d8234f24bdc66f0cf21582443c0cb209a01ea417c7dd0e2d1fb63f68d23033632ba3f6c193032232d23e3c6a507fa0f923dbc7f90f8d1d963f787ec8eb31c6406547319a9a41446974321a0a2352a18dc7f90f6d073e35486a706361d94190882f0eb241444438db91a5e019c0e78d6501f607a456080e301ca37ac4bd8da705821cc401b8d93095e0bc46f3809109d643b24bdc6a50d4e25ec3268dec92f713cc4bd4ac1905e414a4bdc2ef011e321a0e7c82f0d52073a4bbc2811b9522661608da6910f414435786ab110e45245844887905e1abc33d866f12ee220c1d2839f04f61cc484148838d4e220a3acc3210d4e35344438759110744a47e3475986360c846a689770eca351c17986af0d562c2420788831a8a42f458082e31a860a6411f8cb1055a03dc3ac8feb063d220e35586af0eca0c846a688871612103c1dc83b31106038c06f86ad0cce1a94353867906160c3c6a18d5922ce2b044bd8b1906f634840be81251132340a584c6a71651221e44187651a8e0c846a682f306360ddc13d8d43110e0c3c6ac91671f8d226609e854b18ad221e0348d45217a08fc881905691070c846a6876506361abc3558b091a86221c441840f08220eb444c4b09905e1cc4580c6af12ee0b8c1408d4a92ef1a9c510488386361d9441783210d5e1aac1368887081e0eb41dc8882905f1abc353809701260b9c41748998d521a9435381fd044634846ab837b16322c042df8b0891071d941908d4d06361abc3538a2111062b4c1bd8d2102fa00cc160829b05c5221e6a187651a8e0c846a682f306361abc353889912ee34fc7e38a21110e221459483c715a62ef46a5875107621f9c3ae82af1a8a) (q (ReplayFast.packedGroup 6 0x79403287190dde032c07b90d707e6006c3c2841f084235ee3fc87e58fca198a3f6c89903ca01946bd82710eaa1f3c3f64d7b81c6035c35382f105ee36e46b9cda7066a0af2395c5050432058407186a5143e0f941bb872b05e20bdc6b08d5f066a40ba395c06502c2079403a872a9a0b37ac50f8d6e99e314140b0826d0cf619bc1e283a5110622dc6788d5684eb079407280e31a0a09d43aa87cf0e32032c31791331c25341607280e30d4a1a9c6824cf186f60bf40f280e501c6019435286a715ae33c43e7875504ea3416316915c99e301943f6c72d03264522395c7ed0e5645223a9c23f05860aaa395c72b0fba1d4c87148b786f61f1e8c181610cde1a9433c8ad70b8a159456545058432058413680e30d5219ec33786a50d4e19e46a18d5d143e0e946c98d9f0a0a1dac2ce8d9b1fe636642b5855b15960f1c5b5476b8d521a948c183c716ed141610c8d5d1b3e1bb40718161143e364c1368d43011a079407280d700ca1aa435385051b160b0415e8037058612bc6cd859d0e4a0ce46c680f71afd1c963548b228a0b367c0b0826d1a861aa433786a50d4e19e42828b2d164616742e28d9b20d22c82282c0e302c208646ae8a1f1b260be46cf86ed0a0a36342048d908a0b09b46a1808d03ca034406b806501ee413c16182c7058a33a483f8d72843343a487282190a0a34141bb87c71b21141687280e501c61a94353864d001508660c780f500ca33c410c87490e961f9c3ee86fd0e521da403c818f03ca019400281690aa6039406e85051b8e156c2348dbe8a0b03d43b5421999e2063c07a81e500ca087410c87250fea1be43b18079007600f4021876b1b8e176c282476b85e20c9a282c0d101ae33b46dd90b71b8908660f280f5031e086410e912d0d561a9445b837707ca1abc1048cf1082a09b406880d700ca45ec046811d03ae42140b487670ed635ec3f387cf1b8e33f46c386fd0e320bc402b80af00f2020406580430a0a44246fd517b8bb2355a896c6ab0d4a22dc1bb83e50d5e08246788415031e03d413681e501c6035c03286a720c61be437e87f50fce1c943a48767043a08648428d4705e20c7c16182c5057a3512842c1e5023a07540eb81691af6371c67e8d1d05e20c7c16190429af71aa435285bd0b8244b44b44cf1916e0ddc0c780f504da079403287c71a96377408e8cf11af6418c37c87f50e4a155c0b44cf184da352c046818f01ea079407280d700ca454c6788da50432421417b874b01961f7427284eb09de1c2c85f8dd4a0c70194831513d98e61d9a874c6a507de34141bb83e521cb09b41048161040d435e06880d7007600f40218cf3216e378a44cc0e301ae1a9c11c823f113142de26780aea11303d4829c065010134160c780f504da079403288b71a8602348a487250e561fd43ee86f90e2e341406590531ae6418e0208078a0a703d406880d700ca01e401d803d19d241240568d8d05b243926adc03d1ab5341607280e30d4a1a9c378864d1b4122de45b818f01ea09b40f280e501c61a94353907505fe19346ac48b783ca35d445b818f01ea01948a487250fea1be46828ced007a01e26bac18f01ea0bc483a4d0580ca063c0f291490e4a1fd437c80f501ca038c35286a71a0a41d403c82ff008219346854d5b83ae027a685cdb322a63622682c18f03ca03d417b9074916f01940c781e5116e452439287f50df2063c07a81e501ca038c03286a50d4e41d403c82f105ee0bfc020916922ce414a45bc18f01ea09b40f280e320ea0bc417b8d4722ce3512136c0e301ae1aa4353826d116e342c6cf48b7a0c607ec82880e501c61a943539159216e22dc8c58d04916f1ab4354866f0d561a9c33c808f011602446af8ceb1b5a430c7f990310ab615ac2f58daf0bb622da682d1591ab6418c0fd820303ca01946828da71abe03d40c7908901961c546ba87e7000a43a2844d15901ca038c35286a70602414e3268db29aeb418c0fd91591abe063c07a90889a0b418c0fd90511aea414c0c78d049aeb35d46ad906304060794032913d000a44ec0b382f921ad44f66ba8d5b20c6079406b80650d5244f26bac1fb00ea03d486080ed1aea35828bcc065216945ce17c82ef1b71422603290889a0b44fc6824d75837a073c0fd80f501f235b467290311aea35aa85bd1591ab6418c0fd820303ca01946f58d6f1b6203d404782f9216e032c38a87e70e5245ea85bc0e501ae1aa4353917322fa382a6add06304da07ec10181e501ca038c06e80d70d521a9c1bb8d5b1b3e37ac6b791591b62377404782f90502361c85b917322f2382a8b9c0e501c61a9435384ed22bb193470950ef8c1a382a6adc26d01c6035c35486a71ab6342e68591731b1535fe179904e9a1709b468586ed20c607ec6ae818f0406364c8ae81e500ca023c17c90b49a1700fc89f8d0a8ddb1aa435386ec9ab7039407186a50d4e462c83181fb040601946bf87970fea1be46ad8041232243bc6b251919ab601046bf87970fea1be48ac906303f601948c88d5f21df03d48775193860236ca8c8cd7f0f361f9c38a81fb03ca019403a808f05f2465406580f521820a1c6b04d758c1a19546b84d5b9afe1e6c3f3871503f6080c0f2806523220a046ba8d7d1ab6023c17c9192a32335fc3cd87e70e2a45640fd820303ca36948c8808f232a35f28c8c37701c6) (ReplayFast.packedGroup 6 0x86610c820507e61b9e37382ff0602364a373cda105fa37b21f9c3f3043207f4102826d03ca039407180d700ca1abc35486ab0d4e1b9c6d08d591ae237b47099041011a032c38a87e70ea21fb46d982c1006e08e42578e0d0b3a09c41bb876b229e1c923f6c26d1ab202340f280652082032c38987f70eb61ccc07280d101ae1aa4353823f05560b0c82281c3038e005c002859d1c1a3fcc25584af1c0e12c4212911b1bfa33fc2389031212a3842373c3f30d521a9c3738d9f0fda13b445bc4f1113743ac70547ed8fda36c411f826d1aae02340f280e501ae019435486a701961c4c38a87f70fce1d6c3cd82b10c1a382c7f984af1c0a105c2128601227237ea3f6c26d1aae02340f280e501c6037406b80650d521a9c1608037047212bc70584ed0a0a18042328e048dcf0fcc10c81fd040a079403286af0d521a9435584f31a0210443f6889b011a032c38a87e70f3622dc3738d5d1b26366c6c686c11a0922661f88bc08dcf1b9c35586af040a07f420880e301ae1aa435286a7047208ec44c82c122d21b046af8dad1a0b0fc42ce8bc08dcf13cc0f28065011a032c38a87e70ea21c443fa87630d561abc10281fd082209c41bb8d5b0d8234143738d6b0b3a1daa6adc0e301ae1a9c6d38db9057a34c616183229a0b1b0437383f11a0a1daa373c08d09e61aa43528bc10dce34162ce8dc091371aac3578219040a07f420884f304da07943528d431a9a34fc6a386c107e2226c37347ed843208140fe8d0109e609b40f2808f0fda350c6a68d3f1a8e0fc43734d0189e60fcc13681e501ca035c03286a90d4e34040e78d431a0a42f46a29121019618347f984af0e2a23146a88417084a1f9c6a7879b2271341613681e501ca038c06e80d700ca1a9c1609167006e08e4671808b0a0a18042328d509a0313cc1f9821903fa08140f280e301ba035c03286a7011a032c38887150e2e1fd43f387dd0df21e6c3a887cd0fda22dc6808d5d1aca35ac6af917f0d82167416090630ba600cc87181870aa60ddc0c04d0189e60fcc0f28065011a032c38a87e70f361fb445b87170fba1f3438887f50e0a086410280e301ae1a9c68286c11a0216746d682bd22ce0b0c6ad8cf89a0b023407180d70d4e369c15e91670586356c6794d0183ca17642e74bbd8d521a946d38dad0d82167464448b781ca038c06b80650d521a9c24084af006e105c21282c11b52362c50f90c28fdb13cc1f981e500ca023406587150fce1d443cd87130fee1e943ad87110fea1c1410c81fd040a039406b86a90d4e1fb47f984ab095e12c420b88b7084a140c8188bbd1a0a340467b81d7217d34160468d9519d2010c0eb80a09a030194678c60110652ef60328d5d1ad2359c50fc601227122de06b80e50d521a9c10c820503fa13cc0f28065011a032c38987f70eb61e943f684af082e3fcc38a87e70f3622dc6ae8d6d1ad211d488048b7843207f435586ad0bd61a9c06b86a901ca081427981e500ca023406587130fee1d6c3d287170fba1e043f684ab09623fcc38887f50f5a1c1435288b70d820f3c5c68b810426176c85f86011b3922de6f48de50bb611d428347ed811a13cc3e38d931132379c2ce877f8c1a1dfa3e3c6a50d4e1b043048b9084eb1aa435382748f2f18345b943f3843207f413680e30d521a9c07a80f701da03e469f8d6f1ae235846728d6d22ce40c46af82759ad618342ce8b728433086413681e501c6035c03286a71a42349c69d808d07e645d413a8d29058200dc4268d3d05fe1e5c28280f701da45dc695479781ca037433786790c0234d42b2846a8a0b419c13942758432039407186a50d4e09d410c8d2705ee34ec8ba83f304da348404681e501c6019435486a50d4e141469b859d0c1a32343608d2f143e348c07a80cb0e261fdc3ad87a50eff0ab431484908a0b0fcc1368d21011a079407280d700ca1aa43538ff3095612bc69a84b1006a009420b84250c0234c4021847108b61e5c3cc879b0fea1fdc3f3878d0dca1c54220801b019614fc08d80f51a02348c696841f8356055a1f9c0e301ae1a9c11c823f058234a213ac64d1a79086633d866f02c214141f98219078a0e9413a837b02c21f1c1e2826d040e37746e38409158509d628283f304320dec0b0867b0cde0f141d2841f00ca03dc45b808d05fa1a943538ad704ea2b4a20fc2fd04da079407180d71aae2ef43a687510fea1f9c3b1877f07a21b046ac86531a8e03dc193421984da107c6a682190a0a05840718d0507e61fb4678884d1bd933c66e5826d1a9a02340b081e509e61b9c150916e8e5718346d346e785fe019407b86e688430b14679907f1af9107e0718161043209b450f8d3f0e56039407186a50d4e358c1fe91870c56002a1f9c21902c209b40718cf107e6353450f8d3e87e7038c0b0821919e234141f7850501ae1a9c39587ed07e60bc417b8d7322dd0fce44c811d011a079407280e301ba019435486a50d4e0fcc6f480f909ca032c38987150fee1f9c37287a50ea209cc3268ded0c0237947f98de70b3a441c06880d700ca006c246803b007a12c40578cf287e71fb41be8379113204740b08065083e09cc3aa87cf0f3e10846f384eb07e5108607280d70d521a9c7f984af1bca105c2ad84ef08c1107e07280e301ba19bc35286a70cf219346f686011bca159423443f3811a))) (q (ReplayFast.packedGroup 6 0x2b4059805909a9220e70484e50d5a1a9426c8cf9013a2d442df8506909b16740f9808d04ea34bc3f6d0c3109a1fb213ace0909ca09d4441515d805603a2896c4f92265440627e9132a1cb449c6ee50ad9c1e023427090e51b620bdc85650e59c1e138404686a7012e0af481983311b8d42566f383152129432628c80e8a12b449c6ea4fbd820e0baa697c0970d4e0c3c16080370d5213f425748838d4a1a9c8648dfe909b13bc2ce808d04321ab435486a704ea026427e84ab095e12c401b8417084a1374441810312ee03a41878dae84eb01943538dad1c12025c58c830f01f209d23f6c4ef0b3a023403286a90d4e213428184f919c236b46af917b013212ac07a803d0962446c17987ec99c313e4580c6a50d4e0c3c326484d89de167404682190d5a1aa4353884d013213f425584af096200dc20b842509ba026c441897722f60c3c1604977811a03e423a909491071a9c17682f301d20b040828da2909b01943538d6b1b5a382407a809716320c3c13ac2c108ea366c12182fd1b0609b6065804122010866136888301ee03b407c82191a8e338c6aa90310caa439210cc88301f203b407280e30d521a9c426912312ee44cc10c82751c161e5c7094275843225dc44180ed01f20394426912304ea07fc35486a50d4e2dcc5bb8b010d8244b2580c9770d52038c072913304ea07f469e8b010aae2d8210cc0e301ca0864899897704ea07fc0fe91590d521a946d38d291b6236cc3608b010aae3182580c27503fa19bc33c856492ef220c07680f901ca2134891827503fe07f4071866f0d4a19e489c8ce1226645744bb8e0b0d8215942ab8b6a92ef213413a80e301ca086444180ed01f244cc8ae9159226207f467086a70cf218347de8193124a08845be8577171d213613a81ff03fa220c07c80ed04324564354866f0d4a1a9c33c84530ad6213458091851a5e2dcc5b08b77230e1834360917d12ee34ea8c3ce130ab634f2697c6790cde114c2b586a90d4e37ac6978ded1bd233cc2ad9031225a31728c2c6790cde114c2b586a90d4a369c6948db11b66156c3608c609603213433c82750cde07f4229856b03fe220c07c80ed01ee33846b9897722fa16745808dc692ef45fc4bb918399fa40c470749778d4a25da8bfccff206238428bece0d1c161b048734b018432456444180ed01f209d48bd81fd19c2047442680bd04da42f420e859d1c261834580827f1b0d35ce6f58de919e616746b94ce1a2d233848188d38a2f736c46758daf0b3a40c46d647ed9b4619546d74275910603d40768ce501f235b4818821922b2357c3f68d7104ea35ba580c065008208f458082b08fdb220c07a87eca2ef34f408e81c8a1df1b04877471b8e36032a7e3c60d09163f1a8b4cd3b0b3a34da8aece130b3a40fa8a7d14f05f20bec8998deca29f45646d39133217d443685f910ca07f1aa4353903ea2731aa43538de51bd63fcc2ce8de6a263430c2ce8db0a25b18346f3510d9b4e0bec6f64ac1a17a1aa43528b770392047456051098196440638887f50df201f2879c4b1095543ae2588506a1d301940c78168910708641458882a1cf19e433784530ad61aa43528b7716d616742ad8d36a1cb08648ac826d21c7073c8908d58a1af183424950bf85f2464a842c0cb20ff1c443fa86f900ca419e021847100f93f162ed8fc4a08b429c6ee504198e61ec27e3c2af0c52123a245c2f9002e00640e4848b0561220e4418219051e36da4bbc55b0d822daa441c0e501c61a94353864d110522de03290f2910725dc136821922b242f40f28065018a356c8228883043245640628d5b20823f1c27688b69f8f086406291591ab6220c820826d217a079403280cb0e221fd43b190670d8236c46ee82811f8e361a833c26d0432456485e80c51ab6079403280cb0e2e1f743c08883079d4106136821922b242f40f280651b66384c82080cb0e221fd43b191851f8f0b1418f4883843245640628d5b12ee09b485e81e501ca035c03286a90d4e220c6ac8d7103fa34f4709811d2082032c38987150fee1f9c399879b039216747068ff3095e381c20b84250ab611642388dfc91070194136821912ee03148ac8d5b20ce220c3048fc6916f1aa435384f3116d3f1e354866f0d4a1a9c33c8d5f03fa34a46d886c10c0e36b48618ff30ab615ac5b54883a17a079435486a50d4e073c44183771f8e357c87381fd1a5236c408e86eb0d82156c646859d21853f1e0f286a90d4e3f1c360908520fe1d6c3fb8713116e032a85bcff31c15421627680cb0e261fdc3ad907f85920aba833d159217a0794822cd651a9a37b46d38deb03fa0fcc69780cb023a1c4c3fb875b0f4a4114306859d09260064898504583ca0fcc35486a71bce46347f983771bca35f62ad86ea92ef08648ac8977109a03146ad8d7c9b77063c8a44d95a21a381c2748e0c9afb066c10c91591afa019402080790dfa1f9c3b3832323020b146d34d7f8e22032a6becd87050237726b9d0311bcd359e003807c9a0b0fc4509497781ca038c35286a7231609b410c9159217a0794032884d018a356c0658d050e221fd43b1918112ed356e8b982f31b4d341606590ed0e221fd43b191811b4e0b146be421981ca038c35286a70c9a0862680d0bd1a8a08fc28247ed81ee03e46b086551ad90fce35486a709d613bc6f38ff31bc9) (q (ReplayFast.packedGroup 6 0x12bc20b84ab09620bb40e091311b6625dc16480ed22f509d60e181c1231207cc04680650d52359c13a9159226242fc0658df51f6241fc6d44df58d56360e145865a9acf026410c86a701d603dc07680f922f60b0401480e909ea37148b38cfa84eb07041e286e70d4e1aa40e18ff3013246240f9808d00ca1aac06587110fea1c1413a82c9057a0b041618037095e12b427a84b10c77196c8b3863b0f8f00f4051463b99f633a467b84750c0222da164c6c10382462404681f3078a1b9c03280cb0e321f3c3ef91311b16180431d42758132023435486a71b660af416082c3006e090c2568d890962426402080a319fd070e2ce81c321ce16741648dad038209d21e9c55303050b260e09189011a07cc0e182ed00ca16741818dc101ee032c38887f50df2036458c8e0d061a379c36082c907a6235c7dc8df50c73010c23e807c87a7032c38c87cf0fbe18ea0e1c2c903821674706918903e6023410c80650d4a070c6d682fb0c721f1c6f383ed06ee360c06587130e2a1fdc3f3875b0e520f4c6b34d8381ea03dc7de8d6a8f8f1a943608891111e03a408991928c7307042ce8e0d038636b417d82c9231207cc04680650c72032c07b86591b8118e60e0859d1c1a070c6d682fb059207cc10c80650d4a1c543f387290ea20f3c6f383ed06ee1f1c6cd83d3a20203121e7c7170fba1e0427b8dff01c2383417d81f30cde19e436083d3079e45f41bb86591b820fc46b58dd5034a15840c141c383821674706918903e6023431c81c3215918e607b80ed1b82459c67c42c9838216746c186391b5a0b24873d1351bcd18e68c4808d03e6382407c806505da032c38c87cf0fbe383418683031bce370436086390c4643b26c1c59d1c1203e40e08e0d231207cc046821900ca1a946c190ad1b5a0bec06587130e2a1fdc3f3875b0e52359c03890e71bce0fb4062837722030e5c84791691b7635aa873ce0d0d4a1aac360889101d2439c087865aa1cf382435686a50d5617ac6b590e58bb62e026b3cd9b047e0bec0468d67055542b603286a7012e2c641608d9b005200dc11c82ff0a0a119446b4d838b3a382407c81c11c1a46240f9808d04320194352850108a6070c6d682fb01961c543f38751059244e41f683770f8e366c1c58dd48f8f019482b42c98b3a09d63e38e0c8387038406d81c10b3a38348c481f3011a086403286a50d4e2c641608d9b006608e412182ff1b06032c02087110e2a1fd43f386f90ea201e4138818706ee05f41f6916906f6379a0e0c08d0432019435486a70386070404c8ff309fa34bc2578e051b6210946fd804308e20b24707903119fa03b413a82ed06120c4c6e38d9f058e08fc155807d18e61d7213ac09909fa1aa435382748593023403280f909c644cc17683151bd607c488441c18ca2070c705808d00ca383c07c84e103820bb41848315061e371c6f58db103e20b2487641c1838244ca157c4e100ca1074157509580ca0abe23a845a8383070c7058e0f01b6035427f8e05083a11d484a8deb038236c415790e5218d0abe10c86a507d211d40e18e0b01f2023403282af05de371c370c3fd1bb90abe27082ae8383086435283ed06ee0fa470780f9011a01943538b190582367c11c82431b0e010403e86f90fea1b8400d81c1215942560e184ff1c0a11d406a80db09c203e4046806503e209b46d882f9055f032c38887130fea1fdc3d6875b0a1212c424384b3096e0abc6fd8cfd05864462136c0650d4e2c641608d9f04860bf41368d86838719440e1508581ee03b46764df98b3a07cc046806522f6430c6d480ed007a13bc88047ed85920aaa0e1c1c3062a0bb407380d90b3a1aa435387ed2272379c6f484ab095e12c420b89768fdb070c189830905da039c06c859d03e6023403286a90d4e1fb484a8ff3095612bc2588417084a439c6e28e011bf203dc2779084a20311c488450e783e6023403280f909ca25dc0658df10e2211ec80f50c988e222da84ac0651c1237046cd80f909ca08fc06587110e261fd43fb87630eb60c8c6b3c62305611fb60e1830f01be16740f987ec83871a9435388830385213635486a71099070e35286a70c9a070c6b3859d03e6023410c86ad0cde1a94355867909be13fc27e8dff1bce425470483ed0ad645a487380f906ee04742ad85bf0dd62d8c17785eb1f7b423c6e04d678b3a07cc35286a70c9a023410c86a50d4e036c26f84fd1bce38246d683e901f22c6415e8d9b20660cc46e041c38d4a1a9c0e1888389f21932426c09904eb12bc01590c88387440413a82f91f7a16740f9808d00ca1a9435391691c12047407c84e501961c4438987f50fee1be43d687330eb6070c3268e0901f2036c06a84ff1bfe11d46b38883055509d62ce81f3011a1aa43538275109a026427e802b095d3ef62ce82190d5e01bc8c884f90caa3ef48648dad1b82464c074809319f20b9c1638826a32737046d683c50d5e1aac08881071ad6104467c82e71a0b0b1c68250c98d521a9c04c90c909553ef635786a7012e0af416080e904863ef28c8c06f109a0be488086a50d4e1934046859d1c1203e40f9806509ca032c38a87e70f361c4c3fb875b0e661c443fa87ad0df201bc10c80db01aa13fc6ff84751ace0aac44181c3022e005c002918d88b201ec8c5c553030e05fa6b3c0651acd220e35682c31106) (ReplayFast.packedGroup 6 0x342c181823b20c60b041388187005200cc1bb837b02fa34f238cc3130c991b861bd907485930bcc17e8d8c83871a9c184864c838304741bd86ea837f1aa435381c1038606fc7f98e0505921b841458deb0c76431c0f38a568c77384c31d82fb09e20234032823f0dcb1804282428b8dc202340f8828a8dc303b407c91828517384c17d86a70d523fcc70284f10132019406587110fea1c141458dc72036383c81884f5111e33f2145c6a70d523fcc3708e131c0a13c417d806501961c443fa86f90e2a1f9c3cd87510516384c17d8e0509e208640328d9f047e180413b887d08b6117c1bb837b0012154c69d807b030e060a164c1c10386384c35386a9037e3fcc70284f1013202346d88b191b3e0bfc3008719059237ac0f886e48e33070c6d881bf01ee359c1818dc68dcb1b8435386a91fe622dc70246e18d4e1aa47f98e0508e211d46fd8fb11c1d06fe0e181bf01ee371c07c86591c1d12161819166837f070c70581bf090a37aa31dcd9f208a0312242c1c10386002c10c86a5060e1b841f442c9811a086403286a50d4e025c58c830d205e367c16083ed07d20b0c17f823906ee0fbc13887550e9a1f3c3fa87190ec6032c18f81e71b8e423c6b741bf8382070c70984ed011a01940f8830101961c4c3fb87330eb61e940df91591f8e36c20dfc1c10386384c276808d03e2019418080cb0e261fdc3ad8d9f037e36c4306823f056106fe0e181c11c2613b404681f100ca0c0406581bf1b8e09d604b83010d4e43b416182bf04860b3c6c341bf812e1c4c3fb86e50e221fd438281c3011a0194353830322ce0af41608cfd058608e401e87c7013e12140df801a8387070410c81c304ea18ec42682c901ea03b407c8d7306222e3406242c984ea07040e1863b109a25dc17d8099231207cc04680650d521a9c06587110e2a1fd43f387050f5a1e6c16480c51b7244e46788de9143e35ca447c2c7111d0b260e09189011a07cc13a81c30c7621344bb82fb00ca032c38a87e70f361c443fa87ad04320c144bd9099043225ec35386a91fe61ab435286ab059237e4678c09900ca33c26f6c4750132019435486a71bd942666f490a71bb141fe06587110fea1eb438a87e70f360264678c6a90d4e11d428685090b7a12c422c8417095921360f9808d109a0c1484c884d060a0aa467886c1105a40c435286af05ce2894142828f19ce36da426c21905162134416501b8d56406a6f6d09508be105c2de90eb095933c68c482f900ca032c38887f50e0a1aac6e4901b01321aa4353917f1c22287e16384f5111f43cc3e3463b84ea070c0e0863b111e287c07b80ed01f235cc183907e943f07040e182750c76223c04c86a90d4e039c2578425082e0bb48c481f3011a019406587150fce1e6c89781c112ee019489c8d93143e378a447c2a9078a0cb418b463b8386086431d888f01ea03dc07680f91ae641fc5c6c97b211e35b2447c275038218ec35386a903863fcc4478b8d231202340f9897705f6019406587150fce1d44678800b1b252e360058de4911f07048c4808d03e609d431d897705f6019406587150fce1d443cd87110fea1eb435386a903863fcc10c86ad0d4a1aac4bd888f05922e346f68df99bca423c6b485eb21c937b623a860110a6364c8478d5c85931a9c3548ff304321a941648de507d20ff46e8488f911e38024bdc0990d521a9c6fc488f85f6086403286a51b3a37a411f860107da0ddc13b463b83821a9c35481c31fe609d40f9808d04321a9417c863b0d822e34426888f01f237b2447c6ab0432213432d918900ca032c38887f50f5a223a426c4f51099223e36086a50d4e1aa4447809904321ab44bd84ab095e03a44269067884a041426e497b8d821a9435386a91fe62e348c484f520ce18044bd8d9ca0cf0a846e8497b8d4a11d428685bd12f62daa31dc63b01da03e48bf463b9b4208fc17c86a70d523fcc04c918900ca032c38887130fea1fdc37c875b055618ec6e48fbd058e109467f84c9095937e627a811322ba12ba164c06508ea0b2231dc2a11bc10b2604c86a90d4e17142df84590a0e105c25884ac84eb1a9c35481c31fe607048c481f3011a086433786a50cf209d44bb82c922b244c46d3831107da359c1bb83971a5215ac08e855b0dd62d9c3188b6a8593070413a8977038602648c481f3011a1aa435382c90c76039c176830d060612bc89c8d931b72109430080f72192378a31dc2c9038209d44bb81c304321a946b3863b0dce0bd417f83e91b1a0ff46c8463b8d521a9c04c82c1006e12b425884af09ea0af41618ff3231207cc04680650d56032c38887f50e0a18ea6f6cd9d0c0238024bbc6f71bd90b2613a86a70d52070c7f981c1231207cc04680651b66362c6d382ff12ee359c87f82c892ef07046d98d8b05fe44c40e180990d521a9c07384ab095e12c420b842512ee37e2164c72904321a941f68377216634a48938da484eb070c04c81c1231207cc04680650d521a9c13a80e705da12bc21282c922b20c148988da91b46010c23880f722110b260e1827501ce0bb4164830320ce426607b80f920ff42148188dc4a0cf070433786a70d52070c7f98099095e1094255918903e6023403286a50cf2032c38887f50df23ef4360882d0a2a2e042de856116d53ef60328e0720ce37f2164c1c301321aa4353827501ce))))) (q (q (q (ReplayFast.packedGroup 6 0x87285bc41d21ad18ee31d8db0a16737d40e190a71bba19e46fa81c304321a9418283ed072e19bc229856b0a06423c35586ad0bd606fc35486a516ee2db42e08b60896b369c6f289771fe6379c30684b5092142b65b98b770c5a2dc280dc1c9000a01f26fad01b0a0637d40e1501b838645640df86a90d4e13f427f8cf718fa37666d58d091bfd33de0f881f31bd531f6046806519ee032c63e8dd905f2372a6ecc1c322b231f46d24cf798fa11d438887f50f5a14346ee84751b9606fc35486a5203617045bb4c7d850e070a5c4c6551bb1070e0e1830704324582395c2190d4a0c1c1f483fd211e358a1e7cb89019509b617b9056838f1aa435380970e56231a0e1c26d038619646f441c3837e071c35486a70386462470984f109da42dc63e41c389be070a0e3c1bf0d521a941e781c3038e367c46b8da0838f07c4046806504da0f3c0e186e701961c5c3ee87cd037e1aa435286a719ee114c7f981c7215a2dcc8778b76a15b01cc10c90ad1c1e36c43a9c1130ea542b603981f1037e122e693855308d1071e0f8808d00ca032c38987f70f4a1d6c39981bf0d5238443a6903f022608fc245848d10e2071c15584b1013a0b0c0598cfe99ef1b9c0df86a918fa378438987f70eb606fc04686a90d4e1d3411f8a5716e50f3e13681bf0d521a9432986e7079e33dc27b8e0f11ae38421e7c1f1011a019406587170fba1f340df83cf1be3367c6d085551a4d0f3e0df86a9079e37863008b70879f07c40468065019606fc10c86a90d4e384c708874d09ea0f3c684c60b16e52ff63fb87a48ea7025c18180e888af0264255426d837e023403286a90d4e115c13688b70ea637ac6f281f300e63fcc6f381c30dce25dc06587130fee1e948838df0916f1aa435384e509c2226a3a9c26d08ae06fc0e186e718fa02340f88065019611fc35386a91fe61c4c3fb87a50e661c443fa86f903e206fc04680650d4a22dc3a98b770392001403d81871a12435c5fe4d09843235c46848de08ea71a9c3548ff30e2e1f743e687130fee1e940f881bf011a1d343a986c10bae173a684c10f1a11426603280cb0e221fd437c807d000e141284ac2bd208b0cec074477f821e08ba136c457037e023403286a90d4e036c07384df04da37ac6f281f31fe613fc6f386e712ee032c38887130fea1fdc382875b0f4a37c40048019208a1dfc6d350458d4e121415e8cf3058612dc0514df1a1ae12346d384b7090a33ca5fec6c11c151d4e7058db1091a121425b8cfc84db115c03281bf0ea6137c04681f10dce032c67b847f0d4e1aa47f987130fee1e940df86a5116e37c413686c117f909b60f884df01ce036c0df808d04d937c638987f70f4a137c06a80db037e023481f848d096212cc25b8dfd19fe0164057426d84da382c86b8db09a4f1b042e948b78e221fd437c88b69a1310241164cf7837e31f635486a51c0a381c46bc6c116ed1d4e0f884df01ce036c04686a709fa13fc6ff8d9905fa032c38887130fea1fdc38287330eb61e943a9848d0012122c6d58485057a33dc16180a28ea70bf406a80db011a12c425984b71be233dc24280591b561d4c0584457837e023403286a90d4a138c23a8d0903861b9c22b8deb1b2625dc0f986010196322438887150fea1f9c3d6879b0a1a170469344579a12070c373847509c606fc04681bd04320194354867b0cde1a9c0f880cb0e261c543fb87e70e661e6c693855318fa043c22b8099095e00ac01a80e906062b040c2817f034a0e7222bc7150fce1e6c38987f70f4a114c27181bf011a115c84a904511ae180424690d7096e362c2428ce8a08b155470944578d521a9420e84571c16383481ec6c1191131f603284e308ea070c38a87e70f36349c38987f70e661c443fa87ad0df207c435486a71ae231f404c84ab0962142263ec5030d561ab42f5847509c631f484a86011b3e214c6ae4d718a061aac35685eb037e1aa47098d711f8f176c5b64c7d837e023403286a90012005c20e845700f607146b5820f18f9349e229845908be105c20e8d3111ae3832684c47509c606fc04680650d521a946848deb1b2607cc32989770dce18040658c890e221c543fa87e70f5a1e6c28685c108bd342623a84e30632023403281f10ca61b9c06587110e261fd43fb86f90e663f1c2a98d2701c206fc10c80650cf619bc81e818502fe0e740c381a100f601046844d27811a07c403280cb0e261fdc39980e701b606fc0de86a71582461c13682c10ab608e43728d269f8f1c543f3879b0e261fdc39981f108ea138c0df808d00ca3f1c22c501b80ca1c4c38a87f70fce1ccc3cd901b08b140f60f8808d022e072280dc1f1037e02347e3c017039137e606590d302d1360635286a71ae70c54326487d81961c4438a87f50fce1be43cd887d08b135960de86a503ce43e46b28d67872e0fb2698c6a90d4e342e04c84ae99e340f40744c818f5a14325c6c071060a03a252bc6230555287e23d850683871a940e140818102320410e47198d4a1a9c38c41c183e202340e048b780ca21f6004807c909b34c415f4755812e1c543f387510e221fd43b186f90602086403286a71b7e1d5416182bf006608e412182711b020ddc1bd90631a6a061c0be475586020c8a372c0650dc91d3638a87e70ea21c443fa86f91b66025c58c8da1078a1b9c10c80650d4e) (q (ReplayFast.packedGroup 6 0x25c3ec80df01ce10843aa90ed0586119401b82be8c5b1aa4353862d16e51086307808d00ca032c38887f50df240fc70384211f7201f423e8dfc91331f94091860f0242070c0df82190d5e1aa435286ab062e36cc6d58b8900e61e5c36088cb01d2044420888991abd1f6604b860f0d4e1f623f2ccf7011a019409186e701961c4c3fb875b0e661c443fa86f90c1e070c229882d0fca06fc04686a90d4a1a9c5b98b7710e207245b88015023618b41558d1f1f7a0b0c163805d14a633fa3f2c1230dce33dc307808d00ca1a9c3f28d931b4e25dc04b86010a0a1fb611c82bf058643b23f2c1bf024633dc04680650dce032c38b87dd0f9a37c40df812319ee023403286e701961c543f387510e221fd43b1860f0d4e1f9404b90ed064e0b0c3b582bf06ee08e413847e58d5237846d947d985821f6415e41238fca19440e191730c1e04840df86af0d5219ec33786ab1b3a37a411f81f102460b146c2829b073a103c3b58b228fcb194430781210d4e36746d78de905fa025c18782c1057a07c43ecc2390586048a307c1c30c1e002c30781210386371435286a709f235ca307c1210386371404680651b7207c43ec8dc90602032c38b87dd0f9a183c6df84f700e636e46e481f1037e122c6e3460f838636e40f887d9037e32248ac860e8fb304840e18dc509f206fc35486a70fb212d45808d091b451f660e18db903e204846e28ce10c1f368c23b8c608243048427188b68c070dec56644b58d521a9c87a41218a06070c35581210cb51086046806501961c4c3fb87a5037e00ec0048007007a12340918cff09620b0c05a4123811a019406587150fce1d440df904f04e20ddc3b54121896a08643528121062a0fb4091871907163742091c1c30246360410c86a5062a0fb41bb808d00ca13fc6cc8e0505e207cc81980cb20de36aa091cdbf09fe3602090c4b5037e1aa4353812122b21c6427e84ff1bb1048667b84b50242048c04680650d4a1a9c3018d9316020bc46d3864d01b2034c87682c3058e1082301c4b5024206fc046806505e6032c38987f70e661d6c30181c9002a1fb2301c4b502420bcc0918b011b56231c039847b08ca108c6d44123837e023403286a701b6039c27f8cf71b32379417e80cb0e221c543fa87e70ec61d44876832705861dac15e837720ae36aa090c62b038606fc04680650d521a943538db91b7e07c47f984ff1602370438c8da305922dcc5bb80cb0c1e2dc438986930fee180c39987d903921fe409181210fc9322635486a51b7236346e48dc718fb1b043008c8898c3023403281c322e6032c38a87e70f361c4c3fb87330e221fd437c81bf04321aa443781c9022e005c002811d08b201ec8c58d2a918f023403280cb0e261fdc39987110fea1be40df901a8def36e446b8dc88c63039c06d86a705820af411c82c31fd912d623a81bf0d522cd20e1c2190386456418284b509be18c489991891ae118c6318830508a613bc707897b0caa3652318c4df09c6139c2708719207d12d60e18305043231f425a81c3060a456403881bf011a086403286a90d4a1a9c3188c61211e0fa41f683ef06ee0e5c6b491330dee36ec17d80cb0e2a1f9c3948d65022625ec0748093118e183440f8d6b03ae33e26ddc2191b5e357c6948113031e047407491030126075c6754d69811a01943a68a5705f6032c38a87e70e52359427b8d689acb01946b68dbb1a71318631884b503860c148ac8071037e08645c4913318c235948594c619bd225dc089897b21ce03a25c4c63b14ae2e2462ec8d70f2d2e266f484f71bc9235e35486a511ad295e31d8e1109ee381a3a6cdaf09ee36aa31dc4f909fe3802318c4b503860c148ac81bf04321a943a683ed214e0ddc1cb8b890dee295c31d84530cde19e42b5863094af1d340e182190d4a0c141f68397096a45640df808d00ca34e4694897b05f634dc06590b717fa1c4a318c08d0d521a94353811d0ab6317463086310dd51d3625a81c3060a45640df808d043201943a69133221a032c38987f70f4a295c87281c3060a12d43a6913300e206fc10c8d658d521a945bb88710d8203a40898e108e9b12d40e19159011a01943a68c8d221a032c6f587130fee1e9425a90c9191b13e4707474d896a070c1829159037e023410c80651aca443406587130fee1e943a68a579b4e37a44bb897b216e379a3a6c08d00ca032c38987f70eb61ccc0df86a90d4e1d345b981c9002a295a3a6c4b503860c148ac81bf04321aa435286a70e9a36bc360897b191a181c6d64d658d521a9c27e84f91c1234246d744b583860c1410c84b518fb07c46b2908f19ed12d625a81c304321a9418283ed072e0ddc853908f078a37d48ac90c70e3225da25acdf5038631f425a87192165439e0e38de6a16745646b8c1bf0f2f1aa43538e051b62384c7f987971c1512d604680651bea070c1828c7d229e032c38987f70f4a45640df86a90d4e42cc6b884b4a1cb1c4c3fb87a52193070c8ac828b837e02347098db1051642dc7054d719bea070c1828071037e08643548d71021e21c40744d71837e1aa435288d71ae142ce0e18305226637d60e1830522b208643528df5078a423c1f690a71aca0ddc1cb90b31ba2431c37b4d699a6a36ec6b450c7811a01946d282fb01961c543f387291a5a45240c78d629ba313fc6e85083a106) (ReplayFast.packedGroup 6 0x18bc82881d30066045c09382c10b8612047f990c31b3234d468b808f06f6062c86745c389be04840e780650b86023c06587150fce1ca43aa860d1b3634dc3928d188eab019469e8d1f0e4a36822e1c4df01ce036c03280750b86362c694809106f6032c8698d0c8c5f03e426f80e701b604840e780650d521a9c6a88d591fe644846a99153090a0af40488d4119c60b0c0658041096e445c05146098ca6182482886ed01c21aa406d821903a600cc073862e8e571834694472586f640d2376d0510cf619bc1d2845301ce1a9c06d86a90432074c01982c1217e049c08b803508ea03e428184df024201941578501095a12c439286ed230a023c0df472582420abc85f80650d4a384c6d88d9f1a7634740478601047e0dec0c590cd162d1bb685f80f900ca1bb437b808f20fd1bde6d986011b151bb685f80f900ca1bdc04786ec8def1a946d98d8b1a521b041bd8b168c1304840e78d590dee45643048d448def04846ac86a90d4a350c3008d57207a0c060908d591a861804229830101f2140c26f80650d4a0abc2808d570d82236c376c0cb0e221c543fa87e70f5a1e6c6f646e3a0a218e60e980330c5f19ec337827d050e0e7a307c121043203e482f8d548b97425c37c43f38242086435486a71a9a369c04a83f28b87048410c86a90d4e354c6d683f3a1fa074a157c1f503f234ec8288d56837f032c80f871082470194048910b055d048610c812101d603d407b80f9024606fc8428d611b8a024c005831509f241e467841bf8246048407a872a8247048407b81bf02460fcc37b8dc688430cb407443f3837e048407c81230cb21aa435286a7215a3842091c12101ee03ac0df82190d5e1aa4355812309f219548428db9012621bc07483131b1a0fcc3188acd081e45bc1dc891f02fa04940cc8d0e87e7086409184f90caa048407b81bf0d5203ac842809310de03a418980f51ac219ec33783a5073a0eb40e1c1a50459048e09080f901ee194c6e241218386048400581210246137c6c04121824606fc35486a50d4e04848c48b7316ee18bc70942a987e22c8a090c63902420c4c8964121824604841f98dea8243048435481bf10de18e430781c304321abc3558d9f05522b34318837b081e34ec1dc891f02fa04940cc8d1c855306fc35482190cf619bc1ce83ad07622c8c1f88d6f022208b2090c1bf0386048409184df0842183c31c86e30b860aa435786a9224640c416382e71435170e21081bf0d521a945bb81230b862db42e58b6109d61bb443782a90386086435786ab23261c94566863106f6103c2088229076645d44d1891f14fa05f409c81251a311c9610c86ad0cf619bc35583a5073a05dc1d686f3845a17a2371c6390c1e108409184ef09d2070c0df82a90d5e1aa4705903105ce33f431dc2c7143518e609181210d521a9c31c8e011fe638242758e0e8c73048c09084ef1c1d183e0e181230c1e12d42758dc68c631dac392460f8246070c2778dc68843048c21091891c2613c4276860e8c5b0fc4392460f8d521a9c44d448ba1ee3722210c123038e108486184eb1b6110862778db0838f137c58041238386048c0e3800a87a7019431841c78246183c09082190d4a1a9c18a83ed038e0bbc1e9888306ee02346ce83970e3234e431d8c8d023a07bc6be43d38c1e071c17782190d4a048c145c31507da0ddc1f483ef00ca1b8a0e3c123062a183c090865104321a941f6837707d20fbc03286a71b5e025c58c902f05823674161823905e23fb2091c60f0242070c0df808d00ca1aa43538cf7024645646ad80cb0e261fdc399875b0f4a10841e9828b091637a44bb8de51fe6379c0e3860d21ae124400c84b1055a0b0c1638cf3020e02ca245cd5b19ee02343548871039220b400a811b05560b0c16382c518ba122a145c3d30842048467b808d00ca183c0e1812322b2356c06587130fee1e9438887f50e0a06fc35486a7051637a44bb90b71bce026481884f5111e33ca145c3d3084233dc04680650c1e070c09191591ab6032c38987f70f4a1d6c39981bf0d5221c40e4801502360aac16182c7058a20b424588d70515122e68f8cff1b12016c52943d38842048467b808d00ca183c0e1812322b2356c06587170fba1f340df8da71b4a0f4c5c48dab091601c4234448b9b6606fc2a98d270f2d0f4e09191591b4e10846d98cf7011a019430781c31ab6032c38b87dd0f9a1c4c3fb87a50e6601c40df81bd04321abc355848b0ed61c942088ac1051606941e98d26891745641c791848843048467b808d00ca183c0e1812322b2356c06587130fee1d6c3998421062604840df808d0d521a9435388710392005408d82ab05860b1c16288831a3633ec6c2871900b6035405644218626456435286a7110636ba091ccf70c1e023403281230dce032c38887130e2a1fd43fb87e70df21ccc3ad87510fca10840df812105522e243738cf7011a1aa43538b730392005415582c72246122c3798da0891733dc04681bf0392001408b86a910de1a945bb821900ca415c419807906ee18b40c3817d22ed10863f2812119ee023403281230dce032c38887f50df210846f48de51f7218e46f144218fca048467b808d00ca048c37380cb0e2e1f743e681bf084236846cc8d9d00e613dc2458d9e88431f9467b808d00ca048c37380cb0c1e070c353882d1132))) (q (ReplayFast.packedGroup 6 0x84c672462f859207c4046803b1976335465e8cc100d203fc270823f01961c4c3fb875b05560b0c16382c5194e32e404980570c5e040c056460f8dce183a1e9c03b0d521a9465d8caf19b63efc66c837b07a51b9e32982a30076336c371cfbf11ae336231cccfd1ade383c0eb84b7133d18be35586ad0bd600ec3548fbf19b233547e38cb48c1f00ec0e94219843236c2304c03b0d521a9465d8cdb199e3efc63e8cd88c0712dc5a244b5a2ca028a257c59d22d20dec6cf44ab932a0f1c4cd43d38d822c12190c67b0cde0e9401d86a9197632bc6638fbf0c050c0601d86a90d4e334466d860d1f7e2dca157c75b007632ec11f860b05610a2e38b87dd0f9a36c401d8cbd034636b46d984ed1a8a369c35486a50d8216742e785d30af225a210ccdb31b561bdc5de41d38546331a091c59d1bb904861558015047e07246cd80bb8b3a367a01dc6e300760c0437182af0132048c0e980bb018e00ec09082190d521a943538d431a8e0a2c6a2830d07d20fb416083ef06ee00dc1e984ae8517048c0908d471a8600ec00581d30176031c01d82190d4a0a2a157c6e30246074c05d80c70076048410c80650d4a1a9c6a18d47055e025c817830d05820b0c1f483ed0472412a157c12103a602ec063803b04321a94304828b1a89074e10c905f043200ec15786e303a6048c01d81211a86351c17884ab0015074e10c905f0076074c180c219055f1a9418883ed071604846a541d383a61b8c07b80f5007604848238d3e83a708640e9905f0076086435282ed07d204846a182f12282351a0e9c6e3024604846a38d531a86074c2758d5683a704846a980910076086403286a5019640cc38a86091a8a1f9c18a875117f20fb2091c03b0242086433d866f0d4a0c1c1f483ed07fa0c841d0403b824200ec3718d4c8077048c090803b060201c48ac85c3096a0abc35386a91fe6026409082190d5618bc6a881d3006a183c257462f843218e482f812100ca351c69090bd1ab203dc27880cb0e2a1f9c3cd862f1a62105c2128d4f08e211642ad8d568c73048410c806520a2351c85e8d5901ee13c406587110e2a1fd43f386f90f3618bc6988035082e10946a7804308e24632317c6ab0c1f13d432d44b589fa1c62180c121055e048c16486a70d5200ec7f980990902048410c8301096a35446cc80f720a2074c093860e8603048c01d82c909561a9c3548ff30132086433d866f0d4a19e4180905103a60e9401a84af0dda13d469c8d9d1c22383c2b5837b0d82156c57f4301859212ac240812100ca35646a38d43118a13c407b8d01060234c42128d4f08e24264862801104e50c060908d5909e212044628d430d5213d43178d550602230a255c6a70d523fcc090821900ca13f46978d31006a10948168d4f1a8e354485e804308e203dc03e86f90fea1c4406584e30ca2355201dc4ab0e4a12ac37381230c721b8c0908d590c12351c6a98d511a86024427682af01ee025c09080650d4e032c38887150e2e1fd43f387dd0df21d8c3a887cd007634841bd87ed04e100ee07b809702421a9c6ab86c1007600cc426403b80e6025c09080650e56418c03c8d410076010c12180390846353a395c1210432355c0398065030e05f40bf83770aa609c42e880070b1e01f231cc4ab0c721c968ac86e30c111b963958d3c8c7312ac09186e70dc6114c6ca81211ab2354c6a182af0c0202440908d4701ee0194282823b22a23502317c0970242019435380e7058208e41578504895712ac10c905f0c5d183e69a860f1a2d18be0908d5302422c046a2860b039d183e1bd818b20e9170e8b98d5b1b4512ae091821920be048415784f90c1e13fc26f80651a8e354c6aa8d571aa20bcc048847501961c443fa87ad07e7175c28641238242073c10c80650d521a9c32981231a9a1cc44bb809503a644ec01a81271a26062c1f9808f05f618346f38ff3095e379426f84f50c1e37a46f5847503ee221a1f9c12307e60c0c6d341238ca6086435686a90d4e170c0919159060a417c31786090a06026425584af20ce2e32091c5c30242086435486a7024618e404c8ff3095e354401a81d28c73048c32985c30432417c09082190d4e35443048073012e0c0c84a41238ca61b9c2e181210432019435486a50d4e0abc0918481013212bc01a8417084a40b46a78d591aae231423884f10d82116c46d879b0fce1c5406580ed0c1e40c467141238ca6170c10c812320be18e2371c21920bd18e609082190d4a35546ac8d431aae182408986c10c02025c18188d901d1048e3298121055e1b9c10c905f01f2114c6ca81211ab2350c6a986010245182609090e28b8718242e180e701c2194c8ac862f20a21aa406d82190c7118be09081cf043235546ac897b2241170e0908609055e039c06d8653039e086435486a70dce18bc52b86e320a2074c0198117024e0b043a6860d0b863fcc4bd8e008b87170c30784f71bfd1b8e6aa84f71aa118be337865308a61824073812104321a9433c862f12f638446aa8d9d1c1e180482886c11a7215ac2ad8c748c5f048415786530dce086482f84df01ce036c09081cf0d4e35646a18d532242024424282c119c608e407686e48c13039c07080db0ca6048410c86a90c120abc3929159217e1b8c31747258242182415786530dce03e426f80e701b6086403286a90d4e) (q (ReplayFast.packedGroup 6 0x18247df8cd90d820eb41e981a503fa1a94354896900e6025c01d86af0d5a199c33d86a70cf205f40198125057e32ac2a582d9188a0dcc09e8ab2851713b40d782c903e2023410a80df01c60a9401d8fbf19b233d436080cb0e2e1f743c087cd07a2349c1bb855307a606940c1421980760a9466d41af812e00ec3538cc1021206bc14c82190046013488f82be843300ec660808980da0222090c6ab0c1e1abc20780bb013a00ec09182ab0516086465d8d8b1b3e1cc431d812111ad0a2e355860f0d5e103c05d809d0cf619bc06881fd074a0aa41e9829905c6444210cc60f013a02ec09182ab0cf619bc10c83a5054a0f4a10cc0bb09da0a2c0818093013a183c18b86a90d4e01bc07482190602183437b82af82422dca10cc03b197a086427b86f6851701a430780bb0246027416481f1011a0aa431d8ceb01e20a2c06542ab80761abc3548cdb1b66384c14c859d05c6362413ac2c51435048e01d8cc11b1a368c3aa86f681771aac357860f0822027405d8dc11ad60fc47058e0d0d4a1b0459640bb8c1e027405d82ab0d561abc3078411013a1aa4157831d07e209d46d086f11b3e167444a8122863b1dac6b742758d561abc208831d01f601a427686ab0d5e104409184ed00d207c40468274863b384c2ce862c855f00ec35486a519b632d47df8cd907e21b045e042ab8d561abc208803b198236346b0848b1b9201a40918dc684e701a41394215812e1abc353909d0579048e16481f1011a1aa433d866f0d4a167436087250c622f041d281a712d2085c10a85cf019620bc3e6409d8076027409181c799a20a946ea409d8d4e027418786a52239048e357860f0d4e027404b830f057a0b0412182eb0556040c01482c903e202340e380e909f213fc83682af063a0a940918724863b0c3c3538097057a0b0c85490ec855f00ec3cb8cc08557027418786a7012e0af4161860f059207c404682ab1b3637046b5806907e203ec0e3904e8557183c353809d061e1a9488e86af0d4e025c18782bd0582090c17580290586071c16481f1011a0aac157810101d213e427f906d011a07c416486e70e221fd43b1876b1ade03ec8c042af807632ec65a90c100d20fc482742ab80761ab435486ab198235846e381010b3a03a427c85eb1f8e371204ec6a50d4e0274071911c8553183c154863b06421d5430142a98d5e0b9c33d866f074a00ec3548cbd1b46362c6d88d290b3a0dec3928a0b0532339a04ec60f059207c4046803b0d5e02746688d9b1b5a01a411f82a905561d3417182991ba90aae6d68dc10d5e1aa435282e719f20b1c0788a1b055628943ad87f70e26032c2e38e0a8553370435786ab082235ac1f886a916461a9459686ad0d56382c2df85e916490276307809d0176044415487550c760abc036804d0c720486026875502221a9416481f1011a1abc2ce8d9f00d204843fb87130e9e1df424180cb079a0c746ee875120ad0f36036811103e20f3483584ae89071ab433386a70cf212242418b4d099e3f846fd854f1a3a15045ad4121811a1ccc3ad86ed02410abe30782c9011a00ec65d83211f7e01a411f8725055e06943fb874f0efa1cac5fc86308e5701bc0f8808d00760fbc1e6837702fa045c0e487370fba1d7c15582c5053632e231dc60f059207c404686af0d521a9c173863b0e560b1c0788a1b104628842ce84891b3e032c11f916c8c7700ec3548fbf0c76329a3aac1110d5200ec3578cc11b8e01b42ce8725035e0a641718d7714360b2c7f78cec8553044416481f1007632f46d18d8b1b6201b403484eb0b3a1c940d78fef007632f40d7806d1b6204440468ceb01e2032c38b87dd0f9a08bc2ea85cd0aa6155c2aa8d291b5605fc01a8fae8177183c35786a90d56104415480bb1b190aa6154809c8ea30f1c512829905c518be38b80ca855301a435586af0c1e104416481f1011a1a9c154862f0ea21e5c3aa859d1ade0fc407d8b290912032c38987f70e661d6c09082c51b0e0a646ee47979b8e1dae2ce8755854a1c923a8c09b0d561abc20885031b46357c8bd862c8c5f1abc173862f0ea21d542ce8d6f1a0a33f23aac6a91646286c1f882c719c91d463548d6119da371c0eb859d134518be3548da319d6357c6d881d707e216744d842a980761aa46608cb51f7e0aa204ec60f0d5e18bc04e87510eaa1d3417182991b211d566c68d8b1b3a1abc35682e709b233a425b82c7142d1cc63988d9e8ea302743078d8d0d5e1aa43558411017735741f880bb16450276307862f0dee02723a6c10922211bde03482c903e2180c3a6823f0e62383c27086f68e63180c026810900da1cc237bc109011a371c07f86f701951d36026810900da36c4398c59d0c731c940d780888c071abc35686a905ce1364301872b0c72371470782c70b3a286a395c6af05ce1aa46768cfd0b3a286c67382990e4b1abc33d866f0d560e7420786308c731aa425b8a17168a0b1c2ce8dc68c071aa46758db11b5e1674301409d8c1e18bc16486af0d56104404e810100d207c40468639047e1b9c37bc7130fee1d6c15586ed85864442373c6e71b8a35b470780fb22e11b9e27080cb01fe03f46b046398d561ab42f586a91b46357c6d88daf07e216742ed8bba813b1aac357860f08221ab426c86af05ce1ab435486ab0bd618e42ce89a3168a2db45918a1b013a) (ReplayFast.packedGroup 6 0x13dc28e46578cae1af23f0c1070fbf134405747dd806e113238ec169210e1c723ecc55b02d91f5638b908a8fa715040a147bf8f7e0f8a3e8c5cf0bee09aa3e7c42304291f36639807c8f8f13fc7db47c38cc61db23e0c3e507c61a6c3dfc3150c110aa638b82a88f6b0b0c05647ab824a05f23d2c3ef07c51e8e63980788f37108c2264797820e133c05847958846113a3c7d0810e011e2e088822e884f10a421386828f1307cc38b47838dae1e0634d86088efb1ddc3b6475b81e2011c166875a8ef7044428e47678ece05fa3bac0f105e208ec1668271214a1d8c18f83ef1fb11dae0c786668ecf1a7c1ce43a3847e0ac43ae905504e10e6e1cd867507451d7e026810101110206032808085570094155475b81164382282c0690a090f3e03483ce8a5703bc88d45298a5214aa3aac06b21891d462158fda8e9b03e450f474b89ca214a3a1c2f323011d0604890d68e7b13cc69341c185fa070239bc4eb215d1cce0f490e88e6307a46ba472b81161f1a1b4c05b06d101f6032807c80f3019403c407f80ca01fa03dc06500f509c603482708147022c05142ad811e0ab20e2c08d0389072604681c888bb01ac22e445b80d6116a04fc08b013d123e048848e88b301ac22c446180d6118222fc06b08bd09de034827682db019c0b6416980ce05a20b5c06702d5059e0338166891b0244246449181221242050c08b01410ac604782b08927024424941cf8d4a073a10cc1a504311ca63f7877a8e4b1fe439e46cb8fce1b2a390c7e70f7d1c663f387208e2f1fd46bf47158fea1e8a389c78b0f111c463c587748dfb1e2c3a146f78faa1f4a378c7d50e81198e3fe86628ddf1e0c3f046ed8f061f42374c7830f851b9e3c187b48dcb1e0c3ca46e38f9e1f7a369c7dd0f991b463ee87c08d9f1f743a546cd8fee1e3a331c7e30cc5006e377801a8d971ba400d426d80d209b2333c11d00ce41ea31dc097200118e602d8ff48c63025c7fd462d80e63eba253c099094d02d604980b48163024c05843718d0e0dc21b9c68706e512a604c84a8895b026425646198d4e186213ec07104f90b0604b82c08573025c15c42bb812e0aea15ec0970579187604b8fac857f025c15f461b8d4a1b4a30bc6a50da1183e35286cc8c131a9436546038d4a1b3a2a5c6850a95169e35485a68b9f1a9c30e45a98d5216a22d5c6a90b55169635485a482fb01bc0be418380de060a0c2c06f030902be04980ae815b024c05640b3812602ca0c0c06f030105fe037817e8aa31a142a8454d8d0a15322a4c6850a91153e342854e8b871a9c30d45ad8d4e185a1b7c68706dd0dd6343837486db1a1c1b641cd812a07320e8c09503a112d635485ac88cf01cc233446980e611a2257c1a12209118e2158462891701c47d044898076332a242c03b1981120e01d8cbc88d700ec65c44658076329a209c03b198d103618a911487a701bc0fe81a502f90f460fe806f033a41f2040c5dd08fe02021e6c5f500710c9637e87e70ece0c9a190c0f718810c7603781fd034605f2180c3c105c50abe17980fb055d0b2686e875a855f0fc419242ab806e09aa154c7ad0a150a2e013803508c909d637e87e70ece460210ac07308d5073e31f86d50da1071e35986bb081d048620986b50819032e3c187aa813b032c6ea812122860272090c0cb1b9602740e380cb03a602440de867b0cde41441cf81cf0d561abc2078631091208548ac82830b8604842e18db71ac607d403380fb07e242e48274121812241446918d2b04ea0fc40904215813a19ec337905101960e7c35581c70d5e103c10a8db70516358a065c09d2286032a146c08b01e20b34023809e819702740e380cb007633441468d9b1bce414469b837b0cf619bc1d28dc10d5e1aac2088d6b05170fc456140cb854a032a13ad0511a4634ac69281eb01f60fc482782c3058a455469440cb80761abc3558cc71982450c1798411019504868ac86a700d6225c69a81210dc9032e0489051007633048608caf196a019c0fa83f1227e32ac08c818919b213ac06587110e2a1fd43f387450e5208740b3816906ee16f431841c78076071c14382891989071e04e9143038d085610a8d2c83a700ec66241c78076074c04e90510cf619bc1d282a3038d08561bd8d90838f06f40e7905100761aa43528cbb19a232d4657806905fa02440f5837b0ca6336c276860d197a45548a98485058632e465380ef008e12d42438b050d82336204ec09d0522071c307809d22b200ec10a82750502331213ac03b19821abc3548cb905c609d210cc07103fa0e3c0be421580763efa0e3c09d22b2463a0d7c1fd01d1048e84882b0824313fc38c409d813a352c01d82a5196102ee0298fb2813b027401d8cc7054a372a04ec03b038e048405d809d0c1e00ec10c8123035e085466c82a51bb9085627682c903e219ec337859d0d821c9431883a503fa0694152808d17961aa435288c9042a33d406980cb046a1c5c2ea87dd0f9a173a0d7c60f013a02ec091812104321aa435381af0516367c6d886f70c1a0abc31d428b813a02ec09082190b3a235a0d7c03b0dc5048e6e381230b3a06bc3924219807619ec3378cdb1c2616743188fd907490486307803b0d5e1aac2078121054a3342090c6ab0c1e1abc20780bb013a00ec0908219054a32ea10cc21907de01a414582a50076)))) (q (q (ReplayFast.packedGroup 6 0x184421984a899571b5c2f2852d19561582553caa71ba223a409e89d09ba304e409f8952954f24244c8813b154d37262f7851508991cee037806d045206ca0efc73b03bd371e2968dc58d3e1a0a6e0c6df1fcd36fe34f856490971a741ec884a9b7714bc2d38aff1a0136e60ff8d2c9b6f127c26d4db38d3e15826d8c5bf0b3d36be1e383f69b5b394c7ab84711eb136ae7a78f5b0c1a3d826d4c8270126025c1988da784c60b92436c26306e9209e43688269b4b20c431388d49b470ef41b648a98b6e22a26d0c2290829367604c80930062007c6ce481d8c5220726cfced11d92075c742482b8b5e3662414c82b1051367622784da905718944154d9b877e36526c9c34702720d6a433c867111921b6313887a90cf00b400f83b90766202c0aa859110ee162c4338ce90afe21b2454c0990126145426c481d8c4e22a240ac099012a16c46c94809902a2074404813f101d207609d8139107520564038815027a20726ccc099012a16a26cac093012e0b9a6c9c52f0b553636049809705d136061e08d809b0f0efc6c34d8b866a0b9a6c3c093012e361a6c4c099012e223a6c3c33105cd360613182e89aff024c04a8ce599ca360476981d91d4135f611485e89ae340243ff4ce59b0e3c5a425c6d90c0520663438ce48cab195440c477983b6075474e46558ef235c436e80d7005a06143bc8d7101b2212c1f68d7f0ca9344e1df8d128cab35f43c185ed0bd219546c2c6bb082935fe06b802d02fa1de46b8888d045235d66ba887690ab18fc32d484b8ef235c467980d7005a06140be87791ae2223411483d110ee160c433852d0a960cfc0e34779911a362441b884b068e00b406b817d02c2036404980950d220ee41f188551afe0e0c3bc87290ede1e1c1ad83f703aa36126c4c02d01ae0edc0be4d879d9636160ed8e989b0307540eb8e869aff215406b80d907c600b40c2884b078e224445b8d7d90ee22346bac58d10b521c62df88709ae32154425802d01ae061406c83e3013202546ba8d711aef14d425a4d7590aa212c06b802d030a03641f180cd012602541e88233116e22441e38f211d5e07647744d71812635c46bb8d7510e135de75781d71e5935d66b88099078e224445b887704263ccc2ce8f369ae3025478a8f2104260f1c43b88b7112135be34d8602816301640584d6d82ee35ae2968564849f093c12886829ad3023c17787589acb13b420e860108c135862548d0b0b6611426afc09109d61c5a6aec2fd03f243ea6adc5d90bba39d26acc14d06e9355e2eb85d09aab043c6a9c1ff01d1354627f846885a70c0c16982430571353e0ff8d389a9b07fc183840107c5352e02880888ff71fec3f44d478dae17926a0c06f1a81351625b84b31d112ef65de84589a87064c73b45998b321ba43814d4180e615a269fc4ff0c110e1608881031d1d0dfe1bf865d070934f62ce848c9a77016c0ad4d39860e0f8a69bd0410a1134d63d187088fa7012c3e94d2d812e0c340744d2b8a82165238fc47d0a821c7c03d4d298232047473c471f8e3e050a693c0671bf1349602f80389a471b5c3044d21866e0efc05482e685930bbc18f82c92251347e177823d058a0ab268ec203061a0f8a68dc1050161346680287869a2f0c1c1f648018dee2002689c3310829343e131836c9a1b05441da836e9a1316d435e4d058b6a1522228c5350b4d057e09381cc82b3057c01081588893112401284509a0316c4297854a99ff14bc2a74cd98d4e336267ec6510b5933ee1da837499f305dc67bc69f0ad533d634f839e99e70cfc0904cf18a5a1532676c6df0bc933ae1a383c7070533a62da8ce78a5a152a672c3bd0d79338e1a4837099c30ef41b74cdb8d3e05dc1cf4cd98db61af266ac5b319a3127c2d24ccf8d3e05dc2b24ccb8dba4182663c30d07d1331636687ae998314bc2d24cbd8656411265dc2090bd132e610181cc996b191c0744cb19a060fda657c5150bc9078609f81e099573ee42a44ca78c7e182215dc24305753236198840e99130234045821303bd31f6186915698c301a43cf90f114aa43ec008827298bb024c08180e8988b1aec26a4c418b6616aa5fcc059015d2f2e22b8d0b084a08da5e0c45b0b9601f239bc0670ab61cdc7ef816c977b172c03d4bbb88ee11f47b94b8d809a02ba5c4c12d06392dce0138fa696e314d42d24b29840204b40e645ed8bda1acc2f34747813e1d1c10d4b1987620612582c1f506f6059a580c5350b5e169257fc127158307ec0e64133839a417409985a49107220c7ec43cd8bee0f32559c5f90d05295e087822c94a7038c1164a1f8d3a1822505c42f085a1a0a4d8c7a108b1048e04782f90245266e027808892f716dc26a44078816101c35e497789ee3f8a4b4c52d0a91236e2ab816891b31b5c46bc6450c11232e11d906320e209c2464c34906d9231e2728716918b041485d48c380de081407448b78d36226e36b8602913301ec44bd14d014122561fe83e2911f18fc2e14887833a08b2441c331224906be03781ae90df03b401e807890a7039c28e484d8b721af2419c15702be04a41b6482f8bba141a416c41908b1208e32080e88ffb04940c2440d840a01bc20647f982fe00d410a47478e0e1d1a3fbc427089d1fd61cc83950d05050604f81410fdf1c6438447ed897a02823f3c5b90a951f962ee821a8fc7) (q (ReplayFast.packedGroup 6 0x130c7d88d01089500a66de818b01ee00fc03980631caa0c8437c86fb210e1c1c14d802908fe3af2014c02b003a00a4258844c80c700ac00e844d098612c40c580f7007e01e437c86fb210e1c1c14d8d3505e2018c014c0730052028c40682c3058e2eec31d8f4480c701cc0318ebf1d7607dc6af4dbd81ee00fc039806f08fe066478980790df61c1c6cb8e951f7e12c405182cd05363bfa6cbc0cf003a40025ddc07300de3bfc7a681191609236e38e803b054201cc5dd807300e201bc0cc847d1e1e3d9408c83210df2421c039806f1e1e22d47ce8f2503e6236a3dac0cf003a1ed26adc073004e0bc417e8cb91ee122c626886568f6b1ed419148118aae204238ec03b11621c72699c1db01de0282431c69f07491c7638e858710c52dce0d988d18ad22042431cd41117d1c76036807300de38ec0c6813711a61c7470e80cf003a02bc4348f1910c51c76036807300de38ec08c8b731c8a07bc38e88d091a701cc0378d010ad222b2468c04503b2050a39ac7190e6922d606e802703991fbe02280ef0fdd22c6036807300de38ec2ab8e70915f16e4296854e907b392c727846d1c99204e2368e3e8e630dec398480d859a028a3dcc6db0bd5179e762818f1da9107e2e686ed0e5d0df63dc871106b90de67148eed08ea3bba06fc0df1cb611f47c040df88ee11bc72c403b8076350406f85b5116222b42c388be81bf00ec06f80e1019e14742dc883e81bf00ec4098d411c623bdc06f8e0906f2356c039806f1d9211f423f8f9b1e26151c2ab88ac86f3037c6a0806d1d9211dc239855508de22b42a38e6a81bf009c00e85ed0b6a107a01dc813007638c477b80df06fa350403684730aaa0de440688b503563d0a1bccd4106f10df6039806d1a8201bc7378e3b0bae155c45a837991a6179a06fce311a8201cc037847708fe3c4c0c98557102206ac45f85ed0b1a22d201dc8af08ee22bc06f88d1007601cc03883791dc6365c1be4379915e037c468803b00e601bc1bc8d3306fa3b1a1bcce9d115e037c468803b00e60de47738dbd06fb3be432b4379915e064c17888af01ee204c0fb80df1a8241d41be83790aae20441db88bf204620f2468cd4111a1380e07b82f10e2e349c37c800500f123467cf85750af6234206fc8af10263504039806f01be11dc78385571f3d037e4578e9d00e6204c6a080df01ba01c4037806d08ee3dac7838f5901ee07dc0c9855705e241d4370881106ee3de40dc822907c522be4098d4100e601b44578e5b0aaa11bc7018e58915f38b44098d41115e20340d58ea90aaa3e7a754c07300de01b475448af9c5a3a7477c80e100da00ac36d86510bd206ac45786571a62027488784849df31ad477c85e89c5b204c6a0807300de01b47168e230ab611bc7158e039c063e7e45a858d117d3d9e36f86bd080a17a277bc0731ece11dc77b4f6780e601b47fd8e2c9e8717647274ea99c7639342ab85d911693a7615086591c6301cc74e8e1388ee11fc7c44d5b9a8201cc037806d1c9a356c71d85571169204e70984771025388611f85049c0714547df48139c26204c7018e309adb1a7c6b648b18af615bc4584d3581ee01cc0388f431d5201041668d350e55380e36d803b00e63e2c701847d08fe3e747cf8e211ece17a2709c8131c2638c23fdc7fb07cd3d9e35e8ef98356009c00e836702a93a76039806d1ceb396c2398e5c9ce70b348764e6d8d223896895900e9c2701cc0368e5f1ce211cc2378e751cda388436d8e129c4300ac00e84cd0a8e112a709ce131a8217a4469c1ab1022164c45f48af804e0074343868502b5214673984b91c4120fe7f6883f11a1204e7f688d1102620fe2c388ae90273fb44688e310b2615ec40988b502a2389474e883f11a61a7c1f388510fd61dbc8074e5580e601c472a8f669def11fc77b4e3180e638c477c5001899e02ba718c47700da38c27d0cce91f413fee2398e2e8a5713c417f808d008e14aa7fac67d0ce2159a7f7c2fd0dc13fb62c688889c1306ac7044fe78ede0d7278cc5b919cd3a8e2388f848fdf076c3f74e9b9d363c640ec8ea29d37076c0ea8e9a9fb734042274fc78daa1af27dfc02b003a11327dec68b0d853ebe24f85ac9c0b08ec7024fad883a12325b9c0dd16e53e86015801d089d390e150865a9c4b1a6c74e4e198ede0d6270bce171c4e38540eb8e249c2f385c70c81d91c85385e0ed81d51c2d1fbe05087ef02853dce7698e5a978300640038bc09e2f38b42368e2a9da711d423d8f809d9711d47c54e5580e601c4036847308fe3952764cec90ada160444f4ec9914615bc45a4ea18f860d62406c80d1d4222d42c7889e9d4315e42be88a2901b204c406857510213a76039806f1d3314b42b34e1380e601bc0368e410ab239c2708c1911c6d383e0c48e369c1b38340c781951d853836768818b1df905b613b907702d9382e0c78f369c130374067822e90071c4c4014e078dfe1e7423a8459001201ea702c2f10a091d563aa82729c03106423784589bff0bfc13947cd8a0e1f343d84dfd804a00ac01880371f461532123c2471fc537ee27f8fe291af1b5446b4d678622359a6fcc425094d37d634e860e9be30bd407890fa9bdb16740e44deb80ce07dc3ac4de9820602b26f3c5371bcb10cc3414de3833a05fa6f0c2f704ed37660fa816c9bab145c2f54dd189fa) (ReplayFast.packedGroup 6 0x439c87290e2a1cf30e4625857b17c143962b8858717d1438e602856f18d1438661f857517c9437634586910d1a2c5a548c5771521435e1cd86a09f3316442bb858d12693cf679e857f0b262fa279ec9370af6257279dcf3b1f32177479e4f3b8bb2175c79d501f9fe6115c80f856aa06b40d426d4c33884a12a2531ca631865405e28f8661202d434e2e28fbca19b13fc10a5017a02e153a167c2cf1bc9432621284ac97df15dc2c68bee98b716fc62d50c78b8a16fc6344f0384263c0a631c5c518c543162bd8c62a18716c429785491a02430621290bf80ba113285ec52f0b62152285cc05509b942de3108aeaa167084c6d750af80be016c2a750ad8c560c6432d50a98c4a2a62853c52118bd427627a851508ad425610986f4995f16dc6574697868e1a5c3314c4fa12a42743138c4ea13b188c84aca470c3e2922848c9f10c462612471c13d11c5260e30f86231305423e19f88be957314542f549ffa11627fc3138ab888430d04210508b8c3e188c4fe50858d1a1a8a83fc057016937961a38358985710c46f24a638c42188c5204a3f8b0629824e8c61f13a128f651e8a630c4e189451f4a6394c618a46154c3394da18a46194a3d8c42187c3118a3ca0fb015c057506d868e41b283dc6210c3e305237ac3c70de941e6310861f184541be310861f185910ce21985f8a0db09541ac506b8952419e27a84fd0cb5418654e86211571417e09f9015a02a150a82cc6251865415e21584fb0951414630f8c62938b187c31089c4a09f188430f8a9c93b715c44ed504b862a196a823c6510c1137866f08568a08b1a9434d8682a07f084c106896a9dcf0efc7734eab9d5626ca5ffd03d17fe164c4b5503d8b1a164449c50359a16144426e503381ca0faa475c21311d5316e2e08c5aa06310942a4502d875a0e6a633c58d0af6319a453c01d114d4086685901f81ca05f280dc20307d1402601a802502b5401e29b8038a003187c6284ffb866a0baa362c695078e1b127f6c5150db63d127dfc6d90c113e862db8f9f8db632ba7cec7eb07cd3dd681083e69dc713f418782c1006e342a3ffcee30ffd3dc60bb85689ed7160c2c38c028f870d1c3e1900e9ecb19f433885609ea7080482c46f58dea403a7a6cde71a153d1e10981e29cb7161472d4f45866a196a7a1c5770b1a2f7a792cfe70fd53c7e29c868286fb0df42a14c9980be113a645cc8b193134668078d1907f13c1e2df87fa991716fc64541bf81fe06fa781c3f91a061a8a5d7c61f175d3bfe30f8bc29df3199435e4ef78c3e2ad2777c51109fa22fa776c6d50c2d3b9e19882ea9dc71d941f34ec983f603a275fc339117d3af602f82ea9d7716042c189c09d5b16042c18c0a9d57083c4954ea9a00e0d7274ec9730c3e25e2185c24906160b0274ac0d301a20b0401981cc9ce316042c1856d17e1396e2c0856d1269395630f8aa69c9b07ec119433386660baa539c68b0d2229ca55fcabb0c3e2afa722c5810b062a5a3e6c0f90f991d1e0778746824707c4091408181f20202703c0f91c0d37c60458df09c8303fc1934d5d80d235726abc4e51aad1cde0fb8736901b011c4064ded83e637b26dbc5b31b6d36ee2da8dba9b8f1a146e347ed81e61fb26aac3071aa938fe36b85e89c7b03f43a5474381f61d0a3a0c4ed0e811cf60fc873c917b138445e4869820a21a2699c0451a6538ce36e8d129b3b16dc6ce4de383fa378a655c69b1955359e1028d669a1b0ef46864e31878e4042716c107015d1f7e08187de8e5703b43954dbd8db236f2318c30d0c611f8602a87e08c3b0c2c30e4e1d889a1522704c6010ea937fe18780e89bc336cc1e84dbd87b237d26cbc6810741356e839807a9783041c05942af858a0aba3aacbc10ea934d611f8de0998b016c0ae4bbb827e24042c3890a971b2394471858711d92dce2da854a943f08ec17e827091b704045c648d3809e04940cf815691a314bc2d348c1884618b245fc6dd0cb522f620d84b30919221e0fe8103110d22ce1f48a1f07c522b62fa849d0b59224e120827c90d30b54427c059015920fe23c84bd009203cc2718419107e38043cc90f10d9a1ec422085850a0d20fe23c84bd009203cc2b985790882331428340dd80a60222038c22f1b8208b201dc6011bfd007601d801d00e211dc037806d026e11cc2378e3f1c722eec71e8d411c82155445f806f00da0374013858711a622cc2ce8fa71c6520462dc854e8f6b07a407d8d268e770ddc68e40e1811602447554071803a11dc00e855900e235047cf4071803a11bc239806d00e239ac01d8559026e3e8443440718076063400e8559026e01c403787b50412204407085e30bc21cec6a08893117e161c456854b0ce61a0441f83f7078a0e94301884f078e230241fc7870eca1a8c34688bc81c30384067851d1f3e3c6441f481180e601bc46847b5831a156409b807300de01b45b9471d880a1af2190c26b054d00ae0fb80298ab605a200ec71d007601bc039801d1e0e062c0368137036e35044088f8a803b1c7401d80730056007415088db0052066423f8f75089a01cc6cb8ead01da00fc25883210df601e2190c0ed00e601bc78180711ea600fc013870701420a6c0ec8f471e3e356c4658cb906f63dc2014c8db00761c7407b8dbd031600a46cb8e5505e20c8438090cb0f692eee015801d00c7))) (q (ReplayFast.packedGroup 6 0xdec7bc51df817617ba372c6e50e1d477608481fd04691f9607e87e48f5304b43d451db98c2116c8ecc0130a0b0064282482f88e620ba31ec4f30c79475e1df833105c51b2e3af82a68a4f43543658527229d47561dc91009883127c62051d38b5e169a8e8c1a1239f04940c051cd840a060a8e5c5b108a147260bb81b8a38f05441ba478f81ee1e3c03e51c580be09aa8e1d12d0072051c1b751c18d0219d42b251bf8b9a071485187caa37b419c32085aca3771aec2a551b9843e46de1eb8120a3670ef48d951b5874e40628d9c3a7119146c61df83390dba10428d7c05f22a51df655b895b12ca2a5c34a877ca023167478e4d718d2a35c480850d983f6025408890d8a35b08bc11685b7080d142607f8508a11b07fc846510980ca44228d5c1f70aae453a8d4c4ef1c01469e274841d08b1226608d81e703890af623e84b91131094615e82b904a216b238fc03f0e3d100e20183fb0d791f660fb87d8a34b1064237854108813c2e08384f5098e02bc01284a69a8318fc30c48d18b622342453c0f700f9227e45188a70aee350444f4e0b9e16382c72f51a38c2a12a28d0c13f201d227e00e889ea33f16e42a448a3803a228a8cec5b10d792ef62ad8bbc9beb1b546fa519b815e0baa84ed09d1795381e2718e069c830bd472051978312465a886c3bd22193b8e30a8ee2901b03c440651998b5e11426f1c1251bc532ae2da8caaa19f019c8674bbb82762eea8cbc1e9229d465623d804300f52ef60c78e0708ea3f743998017000a2ef28c9c6d70b5e17aa7fec05d1ffa055a8c8c26305d5343e1e08d0ea31f0f0435e518d865e196a8c5c05d089546261a6836ea22b044488a5187845645ea8c2ccb10d45460e36b86a50d7932d63228cb4a3030a6c175517f860e412a8bec6470c2d125e24b85a4a2f70f741ed80e89ed73dac5f1858d189145de2df9010a2eb024c04c84daa2e7025404c85aaa2e31d444bb84d4a2df05e42b2516d82f20e828b4ca351e3d459e0b783a0a2cb19cc33a8134a2c319fc338839ea2bb09e412950c7a1461bea570c4f50a392ade5708ab68b83431c2e08c7ea2ab0f1c53850e58d3e4392707d12f0cb5383617482eb06560b025ccc64322aa196a2a1c6430c3112162a185710b0e2e62241ce0d1c92383c7144465890a120c232515988aa31e28a9c09922a5455e3549156940b0f1c5025157946a371629a8dc4a2ab0c0c1848618a1d70c0c15c502f81a243aa3d4c20102fd120e81787a9058e120a3f6c0490fd9443e100812d02f931de1018fa698bf317c8878c76a2a7109401c5151884a419c253513fa27e2cdc2c38b56a27f160c89f514f823205a28a5cc4b184e10e46025149861a0b0287ac95b21ba0f9c57087e9068e43d28a1cd31013910c621884a695e70e841ce820502fd2b86579858d15c1450634a8ceaa14f0d246e247678ece0e6a621c1710365145e28b90a718851df66f2877d19d52b9e833845695c32b7c570858315cd449e8938b2a9f33108c8964f3d9f323cf289fc58d166144ee1d0913982621a0a899c0d301a20fa278fc69f1e3d44c62e78643057128ae5168583145544b61a5834d007128d61a7912c8f2f01643cb4581946a297c2c08a4aa25f034c06a864ca25b0d4401c502ba0560272877d0ef126616445f050ef8b16160c49b4e0380d2380a7a1c3a1225a0e722e0c5c118bd16162c28f4321de312a896c30d040a0fa2870c69f0a720d4434146c3a1c21b0a626cb7f16ba25762c08b3c92b725744ad8c4c999f05dc66785690a6e3f8a870c6c5159e16fc56650278d3e409a62cc17707352c2e6d9869f15ef1a041ce4acb878e2b2a55bcb0b15ed25964b28ba1176a16045e34965956e161c2c18b9a92bb304c62c85811935256e2c38583180d17164ad89650b8a257272dce5b21c144a63508682a24f0f1c56a4cf782f633da5dfcbbf0b7e2f1a891c12902561a0a890c1ff07d1447e1a38ace9e1f16fc621858117f5048e11f8122987f1ffc7de4b97972e15c42c589608ae730fc78785890ae62fc2788c9030b262a3a47acf110b0e162c47a4f119456164c47c495592aa161c2c5893a92ab2f8c2c98954929b161c2c9894c972f30f42bf89548a872e5c2bd8ba886af0d5c2a14c3f987e255c2be8be49e1f24f42b789629c733c4471c84751e1d447606980d107d5446e13c83a0a233290412c8a9ea22f12cc3e651118846119a887c487183d44361d98ccaa2171b7c40c5105a1fe0db25dbc3c707e914862918521176d10fe21f9104a20f0a141d05105887a2f6a28bc5230a4a30fa287c5170a1e03a254dc6251535440e222854ea2031b748a54a438aee160c52150ff84be099c01c50fd8772332a87cca650c46327a536c6270c3e29b287bc62f0da61732750c3471d41256e2df85c112b543d63bb8382a1e7282c10a415b80aa056a870d0e117be15e449950e3a1c62fa42b98936a1df163c5f250eb81ca1472874c6d90c2d439e0988180a1cb14dc34150e38ade16244ae50e18aea163c4a6486382ee218a2c2c5851e8539162c185870b1624da2c2c5850b123012626cc4d0b1a2f9a585cb0b0b022b9a5d6c3d11f752ade8708bac952f391454b8ab70b022aa2722d0e31c8a163454750e39526161c55250e18b1a2e5a579caf30b0e2b827a1c96f127a16044ab4e71a1c639c47a190e0a1c7) (q (ReplayFast.packedGroup 6 0x13bc7485283a34e1554748528181f201f293fce83053e3a1293ec0ff0a1949ee1c78e84a4f343cc745527787163a12710c08f1c4149d67408d1d1cf149ce937926ca4e3006401d526f81fe0bfc23a8e089867130c619526d9c2a49ae14c8e848dc339dc6a186e0a4d3495c74252679d060bd407f84751c12499673f828f851e3a12931c20524c205f4010847308ee3a3c7d98e14a4c33a1492fc1a724bb11dc70a5257a4ae39ec1e9925b825a496673c81f31d21495e0f68e90a4ab0c9c741525380763a2a928c2a51d09493e0d38e84a1df235c07445858b0a39168778e450b2616344a85243a4860c4c27f87511fc600dc217827d0b9e0f8432648f791ee23ec314894491ef189c31288f69b3f162c2c88c469ae30cd46b84845908a367a921c75124852896512924f0c4e2e1a927c627249b2c9c1e38ad0944b284c502ca0514493bf672481931df9449e8938b929d83064c0cc819b1d81492e53292498c4a29024bfc55f0d0523e60ba81b691bb237447c897f027a25f247cc139027627e246ec8f911ba04fc477524782f636fa922c6d51add490e9218d509a8b351477a4efba48a3bec25c8e8ea48b12f42598e8ca487193c18984ff1ade19342e7842f1fc549060f4855902d548fe27185dd08e6143291ec4f30e2d48ee02a815ca46b3c3c174522981f211fc286904100f5489e212844ea433005c22c5195844217b28a6c5e10ef5452e1e38acea25704344cd51158a8211bc49950fd878e2b12514c6270c4a28a240cc81902b13a8687f8370900320047e84b198d223a820d9c1bb163206ca6c0c093012e360287ac02d003e0552787c01f005e3c3a718c6dd1031200e4018e30a0032054016801f02ad3c3e19a826a9dbb026404984d89d7719f470c4e9b85960b1c76e4e979d363a5a70cc099012e173a6fbc1d7043537ce34086750ac137be1df8c8c9bb71d444bb84d886a700dc01a83529ba714ec2d24dc385d204140574d718782098c171472ba29a1caa6a4cd87104d32be3eb8e190cbe17fa5ddc0f901ee370a5c6c691225637924c9d0970f75172e2e591a691bf1adc45b87831a8e38fc18a922922290af615e8685195e264c46f813f1719237e4c986871776237a4c9c6870b1604f409d8992995f0af43428687244e35246578f109a93489c34288e50b2626ea657c2bd244e1a143438aa702721a14499858d12a21a146578625128132be3588cae99d711f423f8df6999b425c3c64cc9899e2fe2645c5f10d2d2d4e07c91948d2b12dc3e6432d845243f215ec6952432061c35b86650d621a143358b53243e48ec6648c8b01d20cb42b285e9195e15840b881a5034611240e691991fc63f0c01280af19de35246e98dcd198636d402281d901ee0af2664c6b70d62144c2f24c8b8d6e1ac463fc2210bd126964d28def1b9a11dc1528cc8934b11bc23e8dcf054a333234ac6650d0a19ac73886950ac91df634891848e5306cc15281b48d2b1a1473886650d621a1c335816102ee1a5446b87290ac213dc27f865b066a0cfc91c877c8e531a147388177156e1a1c54b81610d72256c87a83c5078e47544b246958d0a39c40ba923b243e486435b866b01d248f43a88fb70b4a1a543218cb50ca235c44ad913f0d6e13543428c8b1e1e309c8a58c7f090e37ca34ac6851ce205dc55b81610d0e2a5c33286b10c12256c34a89a512ca0f1c67590f50e521e1c91a83f6934b1adc91e87510d621a1473886650c12256c33485ad0cd616940bb81610d0e2a5c35c83b922020f146ed89a521ea400464549a58d0e1a1454b813f1d762692800c685200148f63428e710cca19ac2b04d718d0a39c40ba817702c2487c35c8cb5062a47543428d71156d48d63438685152e48d434282131d7627526b8c68512ca1a1c54b83471ae2256a91dc6650cd600c406d8fe30ace05dc32a5219a4761adc358851b243148ee3428c4da27e313291cc6870d0a2a5c2c08259246f31447568c94a46b312c09f89e8a46719943588608a463187c7b5522f92662a3c09c89baa45b014c3ca522b8c4a2f6a914c6650cd607f42b252278d0a1a1c554895702722752912c9d5027a264a911c62515dd48863128a9e9ae30f1c6b8521f8cca19ac03780730acd48762c5895ea43711246645219844e17ba8d2c04b23492d4e342868714f6268409f8b52a42f0ecc88052158d0a0e741d082052276371c0bf52138db20efc1ec8c8c8fbb008c3ee521181ee418a907c05501694836084822ea2d345a401c44318a6a10c23adc3f105e61d6a89ed13d20c533e62968cf8a33b1a14354919ca41716fc7de52098b5e3e9a903c6bb05cd48168a18425013947fe67485b511ab01742a44845a3fe211446a5203824e04ac2d348c987522322900c51512f547fe0ed88d495ef19cc57b4e0989e238228fec0ed00f947ee18782c0a3f313dc23451f78b721542401c8031b5d3b362f281110bd13a5e7458ed703ae3b3246ace9f03aa3a5a422c1d91e2920c646a883104b221128fac04100f51da636787689c23066c70851f3806605528f8c031089947be01e809e823b04740b451eda24605528f5c24f057144f689e831ea3d315642ca51e7807a01ea8f2c131030930ce27a8c32a3c700848f142c9847a0b1416451e3806a1132841c037006a0d4c213416783d247848418166a3c306247424f799eb2) (ReplayFast.packedGroup 6 0x48e0968e79022e0bdc0f890ab024613f43968e9082470bdc17f812d1cf2059c73f8035025e04c428281f12156045c74881230e5b37b474641239cf2048c31ecd0b095216cc2d3412380d2181430a81231d01141666f8cdd1d2213bc2758e8b1d1a0cde866872d12fd07c617b82ff025a39e40f881671cfe01a4046806d006a18bc74884ef1bf63a2a17fc027005a003c075826f01d213e474742f7825a39e40b38e7f004e00b40078e9305ee03ac13780e91d1e13dc27a8e8b1d223a342ce85551aca4ab439e42f79d2604b473c81f102ce39fc034808d00da0bdc31790fb0da643c417f8553066e3a2c300850508c10cde2a9812d1cf207c401a8e910d82355c4bb8e8e85ff04b473c808d00da07c40b38e7f00d20bdc3ac86e3006a3a4417f860108ce3a2a17fc6c100da18f4302812d1cf207c40b38e7f00da00cc1608e811c420bde2798e9082cf49ec019827c81934a44249406d85da00cc036827d00da0a1c74182f324ed01b673f82f11d06003c01682ed02ce01b470a82fd1d0e009c6aa8e7b01d21d2c74782f71d020bfc74980c9017a00d40198cdf19ba0b0431d8613066e0f8c66383511e3e1d0c7488131219a39dc5de8e8a82cf009c73f874b1d1e0bdc74082f11d060bf474382ff1d2602f417681170066003c66f8cdd1d221d4c1f6908d07d20b041bb83511cf60fbc1fe86130bb644ec1cc81671ced1d4e17f8e9305ee3a0417680330c920b023a5c2ff1d26003c27c87528e871b2430986828e67182433885ac8e5b13f43088d608ccf07e492b838d1d0d0796820927c82db175c2729228818707b47e2402981ea066c03d400fa55e003c333847f1d1d003e3338e8f2532199c747826f03ca1cb473d800f1d0e08141018e771a523a440c8855702d21cbc373874a801f199c747826f0052003c70a80c30e5a39ec1478e7f00d2079417e862f0d9e3a442ed816d256208720b6c3f124fd030e3338e8f04de0a3c73f808d018639e410082031cee3a1c748855702d9003e3968e7b0cce3a3c137828f1cfe1ccc0468003001e39e410082031cee3a1c0c78d5b16091cce3968e7b0cce3a3c1378029051e39fc0f290991d220bf474392c120a61c0c3738e3c8e5b199c747826f00520a3c73f81e524a207ec0ff8e151cf23a1c04682fd213109be07c92ae80534abc014828f1cfe0bf41378e87258241cc953402980523a2c072872d0e633edc744472d80864af20e0c46d105900a63338e8f005239dc0fe8e7b1d22176c2f692b108e6155449b817517d100a63338e8f09c60a3c73f8559005239ec92881fb03fe385473c8e8701f20702014c6671d1e03f4014872f0dce48fa014c191051e39fc92080292575199e957828f1cfe01a40f286671d0e07fc1028203258239ec73b8e791a523a4407a808d0e623a2c39687431fba1ccc7428553054223047418e8905e2010c85a47438cce3a1c74892c1040607fc73d80f50e623a2c3968e79011a0a3c73f806903ca1bfc8318e7d0e8618ba396c4f309d63a4c3968e8c8e870a3c73f82f125851cc63338e87040639e404681ff1cf603d474882051cee34a4960828f1cfe0794277855b0056380c7ee8e830dfe418c96346678cce4a7a396c42b1bf5199e3338e7703fa39ec07a82011cf20234748828f1cfe0bf403481e50ca21d0c749923d0ec5199e955828f1cfe0dec17e872d0cce39ec07a873111964b12963c2971cf91cb63968a55051e39fc1bd81e51fde287c07b92c59cfa4b0e14b8e82a0e741cc82952c183fe081473d818f1ced4af6955828f1cfe01a40f290b5011a39e4100820325794afe12782c0a57b1b8474352bb86f63a1a95ccd431c294ade07b92aea56b122c740402983ca08141018e771a5200a474852b385ea0c9a333c1fd03f639dc3338e78a54f07fc10282031cf64a9c73b5277a4ee3a1a958d2ab255f494470a52ad8da61e72955cd43033607f473d52a98ab6117a953c76b1cf10a1e1438e84a54b08140c252a3821e06ba950c28902414a7e74182a11d094a765058fe284ef0c546fd84ff006203a20b6c1f500ce0dec0b690fb0dd6415400a827682db003c008816ca27304bc89c529b82263a3c94cc4e51d214a5e0c3818f252b05f473b513d8aa639ec2ee8e9109ca07b42e847a585de0b143d2913ca50f154c2ad9286a4cf499c70a4fc589ca3f12949c19b20a5225644a8e84a5231814160526ba4d639f2036c06d021603a26aece910aaa3a44930909720e2061c075845900260024742807b071e0e346398e7f1aba3a1a927c1eb05e61c5a838d071249e4a360d28e848ea70bc417b8e830ea63a02838c1a3251a41c4747528f941618b2946c17709c6138474584631d19493e0bb84df19be33740dd8393071241c474784e324f141c60bb816f02e641c408681b2a0e305dc0b9806f030e0ddc26f8cdf19ba493c70a81bb071e0e4c1c48e7f24f202fc06484df08ee13a42788e8d1d260264074830f1d0208fc138907120a54a0e215862c9a4b3a141c78e7e9713109c692423b84760bc4271806b01fe13f47488e8d01222e2473d81ed21f643c4239928c97130244271806b08e64a0c3cf90f114aa43ec13881f703e60ddc73b8b891cf1499e2398e8301fe010403e86f9212e499c74984fd1d223a34946c555234d4a2e08483851c2a4a26239804125014a1e0c28e76a50b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49bc749845303e20c247438315066e0e2c73b88c3012a49621c5c315001e07bc73c8095116a03a219bc28f1cfe08fc04784e324a2385423a929f05e24adc0328027001e1c5c87d887d0df241542a9905304e2061c0b2833686130a3c73f823f011e138c9288e1508ea4a7c17892b700ca009c00783090e2e43ec43e86f920aa154c8298271030e0dec19bc17f1ced0c2627192511c2a11d494f828f1cfe0bc495b8027001e07d473b830904e21d5c85286f9114e414c004818702fe154c4d8430983ea39dc1bb9268860b3a1433381f71ced0bfe23a9280855f4a5c73d427585ea43ea137c1cd1cf108ee36e918c83e33a2c73f81f11cfa08ec749926f255d07c6178806b04de137c013800f24e63a4c27e8e8d1d22024420e847304ea1d6438b90fb14aa1be48788459250e0ddc0f8926c84eb009c00781f71cee49442aa8e15234e1e7c3d08a550e06414c0f8818705fd08ee18c823b24cd08661d8812083d70a0473e87012196009c1828e87055e39dc1c7821904ea07ac73d42af8df20c1474382811cfa1c04865908701aa337c66e81f504ea0ddc1c8838702d6154c2ac927884eb03ac069827509164a647408385055e39ea182c0d3050239f4075800f0716122c3d28e8086070bc495b8027001e31cc82a9053046a061c6a182ff86ee05f217cd2b70a190b263a88e8c853f39dc0fa86e0851711dc23e8e8b1f723a2213ac0650916224c7408e7d011e0be402090b4838732e473c411783da357a036cfef1cfd009e13a8e8b250a009c748403b862209f2013d26505923a0c13a8e8b053e3a4c3008117007639dc007806d004e0ddc145411784ea3a2c01d8e77022e0c0c1838e811d0e0dec0e187d880db09d4745829f1d26180401d8e7703ee156c03682c4853f0b24741803b1cee07dc13a8e8b0ab601b408b800f06120bfc1828d270dd60a7c0c3837b1cf63a1c2008a56860b00cc04780911d020c14746429f85923a0c18482ff007639dc0fb82751d16156c03681171a4e063c8f0829f1c290b2695792b7007639dc0fb82751d16156c0368033058a180474982c9011e02447408e8d065f0c3c182c61505810b2601d8e7700da07dc13a8e8b0ab6045c6a18d26858b31848ec846085170dec44a8e86804f09d4745803b1cee045c013802d001e03ac13780e91d1e13d474887371d1909d601a8fe3007639dc036811709be13ec27b8e911d1a3a3c0fb809104de09d40e48d2684eb00ec73b85571d2107c60f8807c846b229c0f8c00704e1072692892b8838741dc69a4167850e39fa064c37b04e100ee0368117006a337c66e812d025e04c473c808d0192496c01d8e9306120c4c7418e7f256e01a40b38e8b1d220cdc7468ded09d6424a0b3c0c900763a4c1848e83062a3a1c95b806d1d0a0a9470a8167030e497c0d2905304ea39ea0b3c0c900763a4c1898e7f02ce0c3c74080d306123a0c18a8e8704da3a141bb92b7001e060c14d8e7d05ca0b141648a0507de0fc445b82351cf5059e064803b1d260c4c73f8069025a39e41878e81047e0c2474192b724b6039c046806d022e00d43a7905521a2428c87d82b1039213a430281c2807707c43a780c900763a0c1828e7f06063a0411f816724a507c60968e79019200ec74183031d020c1473f823f24b6039c0368117006a434485182b10392181430681c38b36342c746403b8076059c745403b807639fc9288e1500ca04b473c80c906223a1c95b925b01a60234036800f09e21d6486581f107de0fc473d81c31d0907c695b92b280774adc92d80c901ce04b473c808d006a3a44279803b1c2a07c47f18e8a83e34adc3008e0524d500ee92d8069025a39e4046806d21f643c43ac8a55001e059c745860100760f3c00c800706ee118485a8553030e060a0b3c0c901ce0a2a091d10900861cc2064c0c902460a2c745412383e23a4c0168027001e032407480eb02463a1c0b38e7f025a39e4036860109e20cbc73d81e707190cbe0759251070a11cc7048e1483e3003c0918e8702ce39fc098812f00da337c66e832f08b618140f886830c260fb47408377074507c6007812303e23a1a22dc32f0192048c6b98e86871b02341e791db06ee498a197c02d004e003c06480e901d6048c74381671cfe01a40968e79011a04c4097806d006a00cc66f8cdd0d7e1b243418e9103e60e3474684eb1abe167431787590e361d8c3698a550196174c2a9845b05823a04136837707c60fbc197925488b7181424990cd083a3a2a1c6c6110c790bde1c68e8483e31b241cc83ec8193059c73f82f701923a0426f8069025a39e4046806d08b63a2c27d84ff1d223a3474981f30b3a183438d80cb03e1116e0b38e7f05ee032474084df00d204b473c808d00da116c74984fd1d223a340f9859d083a1c6c065860b0925116e26f812d1cf201b4748860103e6388217bc1671cfe04b473c813104de0bfc7478e9309ee13d47458e91096a3a34300859d24a2385423b8bf68193048c74380c91d0a0e3492b40c989be059c73f8069025a39e4046806d0eb243ec38d8a5521e2032c0648e9305ee13ec27a8e8b1d1e180493884df08e6116a17bc12d1cf2059c73f803305823a3426f808d00da01a438d80cb0c0a07c42ce8e9083e3137c01a80210926124420d84b1089a3a22064c4df006613fc27e8e8b1d223a342ce841d0191) (ReplayFast.packedGroup 6 0x433c73e837702450056013808d0385001e00c92511c2a350c00880eb002a3a0c03683ef064a004407592511c2a01e403b8003000d01b600780191cee01b400381f71d2101de00880191cee07a473d838501d6494470a847f20a5001e00a8e83003239dc00880eb01aa494470a80650e2e43ec85a8e030df24154003855320a609cc22a84691d1501b600c8e77002203ac9288e15011e02340608e811cf21cec83a4015801e006473b801101d6494470a810f1cf607a483a8e8506ee0ff400a808f011a49d200ac0191cee00440878e7b03d2044c74780eb24a2385403287170df2045a007c0191cee004407592511c2a3a1c0fa80151d06043c73d818f001e01b200ac01101d6494470a8065003239dc74381f5018e43ec82a90d50e2e1be404080d502ce3a240078e7f06f63fbc11a80c9019e01dc00a82ff1bb23a2c2a987ce801f02049288e15001e010473e812384820044069827c801f020400c8e771d0e07d49288e1500ca004407580c70e2e1be40b38e89004e003c85a92971cf63a1414081231cf9059e9288e150086004407592511c2a009c007816300f20e1415740c780323a1c00880eb24a23854063829f1cfd031e040808f256902067438081018e39fa091c01101aa048a063c0c7011a39e4013800f0399031e1bb80191cee07d400880eb24a23854032871721f61be486a80cf018e058c74440cf803239dc00892511c2a009c00783851cf61dac13740c7803239dc0fa92511c2a019400880eb0e2e1be406a80cf019a009c66f8cdd0a060a1c08a8e85070e0e440638e7d02474a2c7db8e8a818f09045c44081803239dc74381f5002203ac9288e151fde01be0e480198022494470a8019021e39ec0cd801100320cf40b38e7f02464294040837704da3a043e480110032043c73d81131d1e01bc2a980eb24a238541698e7d1196287c94d80c71d0e44cc35f8e9103d7176c2e84167a4f6020600c8167001e009c0be81230f92004400c810f1cf6044c747806f0aa603ac06992511c2a06ec74881ed1aae1afc1dc829307d6020473e8e8707920f1c46541238df2004400c810f1cf6044c74780eb24a2385408bc47f252500669288e151d063a4400c86f90f5a045c74784e508fe175c17c4117802203ac9288e15022239ec0cd828b20a500669288e15022e11fc00c8e8e822f3a449288e151d06048c73f801101d60c0c3d880191d1e13941f9401980323a2c7488e83024639fc17892511c2a00440758065022239ec08b82c880333a0c0918e7f05e201bc2a981eb0df2425c852823f04e207c4139801908b909c6037855303d61be484b823f1d06048c73f82f124a2004485280271d1e04542718459003209c41bb83d31d0908fe928925c83d7494470a801101d6009c00781eb02fa061c930905283d73a0c0918e7f00de154c1bb8e9105e2494470a801109de07ac0f68e7b070a11cc17f8235001226c43ab41eb802203ac9288e1500ca0b140f88e8f08ea07aa091c027001e048c93d817c83d721f400182fe8247061c741801101d6494470a8e85050239f40f5906280df009c00781851a4a01bc7458027001e06140bf8187002203ac9288e15024607c4747847520a6357437c412382463a0c17892511c2a01bc7458027001e06140bf9071002203ac93087548247009c007818502460bdc74341238022009c007818502fe061c1bb80eb24a238540918e7f05fa232c9634123804e003c93d818480df009c007818502fe004406a925119be33740378385024501be013800f030a05fc00880d524a2337c66e806f1d06043c091c1bb07260e24879406fa4a2140c013800f02fe004418c928d0229004600883051d2100460918e8f02ca01bc7458073253e0a3c73f82f124a2385495b8027001e08fc740809705623a24021847b02c6442437c87010122004485287c921963a34231827109f60ddc69680e91d0e0c3c1bd8e931d0a39dc72083d3078e44f2158c06f1d16108c0378e8b1fc601bc745846724a23854032929f256e0a3c73f82f100de3a2c27d8e8d1d22357c3b1832707de08fc740800f0aa60ac474383090d7e331a184c553253e0a3c73f82f1256e494470a806502ca01bc74584fb1d1a024438d86ed02463a3c6ab8e9085634a7c1478e7f05e24adc9288e1500ca05940378e8b09f63a34048871b0dda3a440918e8f09fe3a4c3608d56847f048c747816500de3a2c94f828f1cfe0bc49288e15256e0194047823f1ad243ec3b08c7302c63a2421187511bf63a34749860d0561058e021847b2501048e328806f1d1613dc03992511c2a4a7c1478e7f256e003c09183371a5a3a047dc8e8900860c243d38c7320aa01e40b1826c861301bc74584f71fc6105c1848e8d1d26003c0398123066e34b474080270e82166c74881f31f4e39e2091d29f051e39fc17892b706123a3404892511c2a05940378e8b09ee0a2c09143379d0e07e4748430980de1d4474541659d22139427981651d1d058e1bb8027001e061c0b1929483e318040b2406fa4a2385423b806f1d1e4a7c1478e7f05e2494470a92b71c1205963288e9280df114c94f828f1cfe0bc49288e15256e003c93781f108ea138c74983091d02025c18780e900de39dc19b880500ca1c5c87d910910fa1be482a800720a60594138433783ea0e2c7434309851e39fc9288e15253e)) (q (ReplayFast.packedGroup 6 0x14dc1e083c9026e33a450243c9868a14dc1df8ad50d6a1aec1c68ad70bd20824582890d0a6e0efc1e08345159a1ad435d838d15ae29c44ca8ad50b3e17242e385e904120f2455c83f887932b5456b83c90fe60f9a1e4cad7078229c44ca86fd0e22078c1ae8847079221243a5459f8ffe3ef42f482091f3a18ac392876f0f6e078c1ad809b0cc2167c240860709762b4c56385ad115a376c7b2438d8d36180c71f81ff071914de29b81770d6a1aec1df817b0de514de34f85370ad12f160c88e22977b024c1724bada2fe0fa229bc6bb0d6a17942b2853712ed2cb635d86b509ee1792582c3f71573340c1f348219afe208255ac1590f9e0552554c035004a0572551cb8514c3187c5c74a5782f204d2519c94f06b90d1635783bf1466298452b834519d204dc655835b0e221fcc59683e716550d161a283471b8e2b0a52ad0e11b8e055452a8a3494af295c5194a6187820efc53a4a5793ce33a43e783c10d761ad42148a571fe2372252bc6711ad529562118cf894a7187c5414a33877e2c7c1df8b2b0b0e2c6a188c14306221d0a50fc13f16b928165388995027e2b224a7ca87135a04fc5af479580be1e52482c25d04ca00e23b4c0fb063e1da410e413d827a253c09f890493cf14b468246f39d9a1bca4e6c52d1f7634124abc6031a8e1c7c71f490b841a32c2431c863244a04ec09c8aa890c7255c476813f1215092e1258862936b25ac30f896c9363187c5a6497f956a26441098a8a92a33bfc5e2494d935204fc5ad45638a6a158c2d248eb8a6a23ac228493596b246844d3473d8e7a2f144f3820d12d9158e29a84511652158a496d199158217aa48ad24d170d243629a86bb08a2169459487510ad123ae34d8b290ac9237e5ac8ead16f119b633a866d0cf61a0495f43f387e616aa46bc5c1191d07be0a4814f0071079e0f381ee8e3f044438f430387720c0a465c4ef2551231e07e923e916b487c46f449b8936374a284c4e70a11229e2748fac855f19a415746eb8dbe1baa17ec6dd05f9070627181c084e71b5413940818782020244cc5b9220511968508464912b0eb4909489381da479a447c03d23f922060d191dc90fb06348d548238aaa46a2408c1d5113120161d791b88fcb16c466047d98d36235a3e7c52d23fd1efe0838cc88f4f0d4489d47a58d0e429a3cfc6a91b8915ce3338572883f107c8a7476b88c6230426c47678b5a173c27f8dfe8eb7040c5fc4759820602ba3abc05b202507be0778df6823b07bc08e4755843e04823a9c2c723dd1d3e02c8425099211323a5c0f11ce51d0e3398d968e831d0423b847308de39aa3a0c74108fa11e473747419f3611fc73346779ee63e22157c6710cfe19dc157473d8e7a083c10b89b48e7b23ac496473b82a2339a39cc6a51f8d1cde10988028e6347943fe854a8e5b16dc8c1471f89f20102317c62f1a091c6637285150db608841138cb50c123bb432d869d1a711c2e02c8de88dd716d46be42818d0a0a02372c6db0b6e2ae2369c3bf0dba323230dc76702f916a636985a90b4a080c339861a8dc304cc369c6b30e6504ce09985a88d7f127c2d2853d02ae017402a8db68ccf199c2bd894c8ccf199c2bf858b17bd199e49985711269190e72d90e317c225442be8c388c7b0ec41d481588c5f17945d685e88c270d4c505460d9e523c040c78e528c1700ec15346018c3e28ca2e9c2250969174629a8cd486af0c6c1ab8d7a8093012422086e501410306060867d188114161e685ce896b0cf420a44af83d2086a249c1970fc912460cb87d288c3059c2fc90030046055222ec52f19a1116e08791ac882f45ec92243fd8dbe0eea039c0731f310fce2d281d087d739ac25b8e68879f008c01981568757034c52943a780ba1fda1d1c10301650e4e26e85b31a16135a1c8c63f1b790e3e27785d90aaa11644c98594871b1efc30140bf8f321bec22c80bf00f50e2e8e884af1add0e1e27a84a6870b13ac2ec85cc86f7046c38f433789d634f2193c0cd01ae08ca192c279204d0c260959006860b4a848164303844a40a217fc3b70b6a05442a586810a6214cc75042fd877e467217cc0551c590bde09382c983f63e9a162c1030563015405742af9416119a14fc5c119350a4e01b82b9057e0c3c456428f893e223a145c6d50c7e127c39942878db63ea2140c6db1a1109d61328ffa84e718fc3074271841a1df2137c6a70d7909b6321882284d3111c4084241877a33ea11fc3bd2366016c8da423586920eac0a6837083f30d241d58cda83eb1ad435d8c7e83e30d241d5902683930f0413188c8838b0ef41a491b3074e220420741c389ba13642128d0a82cf00d40128154827b04f44e68139154504f609d813d131d05960b28ec3033238da0b2c193031a38a20a1c6730d020e7a091ce111df9045e35485b3019f1a1c8c740cb8d4a44d41f440c98e32050a063c62714c1030624f85ce810309a40a9837280ef135453484da80df19fc338839c80db13940fc871680830c546a9402781f609d200cc90d12520f1c48a401583b61d6a004c4e501e612dc2ce81c50e7242ac065870b091a0024050401181fa231a007c3bd2369001e26480b0800b4994742800505e20a84741400582ca01bc00280191cee07bc73c800f004e32e2002c00f000e39fc00a80191cee004407592511c2a019485a80050082) (q (ReplayFast.packedGroup 6 0x30e45f486d50d4a033c2dc8d688b43180459c861f0c4a2cbc6a18b3a83bf077c2d04601967228a46a386009c2b0ee46f74e118a4a322a704cd3f0a95255e4ab86089c0b034c7e44d6f8c2e07fc4594c7781aa0394116485198ee214425b84b31d6121467c184bd1d650fae1f58851096612f470f4c779d6a3e3425c8f849817209c6e94beb98ee35ba49ccc0b127215fc5f54bcf8afe2f3a600d0c30fc92fb6600857717d9238e09d88e29c070f3c1b94dff8db237fa20bc7d9082d37fe65a861694ef0414059401d803a29da5dac01d176919e600e86788a77007429d4957803a255a538c01d14e129b600e8a6c91130074444473f803a1cfa2e4c01d0b911d5e00e8756920b007448241ef803a07ba3b3c01d0ecd1c7e00e871e8e33007438c4421803a1082282c01d0a090bfe00e82fe86130074184426d803a09b220bc01d082d09de00e82769bef007486d4b89803a2e226f6c01d235d010600e80409bb300748774dd3803a45ea6e4c01d230d371600e90d88477007411d4dbd803a470a65ac01d196936e600e91529b5300748ab4d97803a44b2287c01d0a1d28d600e8a349aff007487f4d7d803a36e2696c01d1a5932f600e8cbc98bb007462e40e9803a03a201cc01d007134fe00e8fa29a3b48ac605413b827e04ec480428f8c7e127c1478faf04a219c41868272981334746044a2f8c5228ba68ec6251a7d30266048bd49a3318fc6918d19039e19cc34e8d411a3a474a6b4c625165d359630f8b3a9ac344fc59e4d5f8cea19fc1a58d5d84e618ec6a04d5b84521b926aacbe9167134a600e8d87067218fc6aa88bf1fd2146428884c522f634a42d64d578d3634d26aac63f2465354e16091fb061a183a6a7c3c10daa1a94343863f066a196c45891909937326c300c6270c01351e2db85150daa18fc32d863f0daa17ac0e786090d3a353a6a1c5150daa18fc7a24c3998722cf489f85150b6e351a61ccc39165d34fe30f8bd89a7b1a7469ac6d5194d34a63388272981318846044d25877e105221fcbe5087e302a68cc5af0cfa19c42d286111a450f3600e83cc9a1b007441589571a451c4600e91048af315e438849b9951a2f3409f89b89a070ee40904cff888a467a67dc12502fd33e689c817e87d70fac70d4cdf8272408a66ec68116e5336e2d88cfe99a31acc32d4cc789c61162660c3c5039d215e340836e803b007442b4cb19ef23c3263fc5b50bc9174e7d7867d19a90ed61dc85d280e736a40a882411a1a1a042a6805f00e60ed41a68675077a406463f4c9b9812188c5174c8f8b5a173c18791ea991b0c343364c7fa2020a740db85612549318e43686c698c33254620c625184d30e63128b3897ef2d243148a1c97e3189c5114be98c4e28525f0c625142f189c50b4a4f87c24912521ca43149e15c45224bb9977207640eb8ed8977300140ea8ea492f725ec46d4bb5812a3b225d5c6b10d721052242c485177215bc5da4b9381ae0fa222fc4f108bd19e634f85671fea19e43408a708147138425b8507209a028a56ac5b50aa129de7d1854e94e343948b44a6d83de153229ec525175514ee35486830a7a14ec01c414181e201140a04a5589ce1432516c24b05cd255e36b8956943f134c5fc49eb8a36196a4aec8b30c2d253e13c82a68ee720448638772927b17dc15a861890db0f04436490d89fa468a3c4c08d0f11228e2ab811c895712ac4d6489f98c6325a444c5f50bee07ba426c6851099213e2c38583145921261cb803a8fff3aec8b941bf89ce06fa3c3ce9b0009050608d81d902811e167ef811c8ee700fc07a819500f1023e04782ef21f515e62a98f3d180a15e449e47119e7a258c5f8858f18d11bd626c884f09a91b1e3638c2d0c522992363c62724910d6e53690f8868b0ad42fb915c8497092c4d5834504962dfc125895d04960d6c5ae46938d2616fc363435b84960d6c493858f16791bc65c28625169d0d6e125871106b60d1c6b68ad486b71aec67381370a5a1524125888d11121e1410987111ada0d6c56a8773212a34643788b930632078c34d809b0de91e1612583bf16551d960d282308e230f041258a8483871aec0e143c98d36108c69f8fe284970d141258b790c4a187c5a383c916f9181e40690df22250f26388852d068a092c45188770c0e0f2435d86af19ce152422384450eca447c34f85c9024a15923b2d0230d1a2dea388c345227d092e1a2913f077e092c388473f8a5a339c67c81ef08461522388c58d1635197658e8625164d092e125858d1339092e2c6885b066a16442c68917068a227c10986070792092c3b887850f0e1dbc3b2835b0cba1a8a379c9190c4a248a125c3c50a5a1aec2a48ce70c0e0f241e086b90d5e092c37981e301361bd434d86fda1fa2cfa37ac14907821ae435790830eae07bc12782e48de71cfc802900f1589181e1a283c114fe163453b424b829e14b434f8cf914aa108c33f824b03dd172651a80390bee371a2e3c01f23e1167e4f5858313ad14de30f88de87931aec1a2813719ce44fa1c6c4fd094d0d161e086b50d760d141df8537071a0f242e386070b92167a303cb93150a32ec37a459f8d6a1aec1a2859f0791172634883c71c4a2a1a2e3c3450d6a1aec1df8537071a0f241e0813719d2253c2e483c70b8d17265428a1f1355171e35d86b50b3f17a4104877c8793) (ReplayFast.packedGroup 6 0x1df46d783c50c3e305445b8c52927324242c58bae92132404481ca31107524062c8859312021a4435187f30e2626f42d0820d1b5e301a480c5910b262e6a41dc83b1202242449c8e41120524e634886a30fd61dbc72a900e9213242434886a30fd60d1c811813719d2187c49c4943928615ec49849398ede27742bd8938920320ec72289010b72251630f894490771a442c589cf152a26bc35187eb0ede20ec2db86211386364c54c483b8afe162c4e586910d461fcc38989d7131a20ec10689571b5e2aaa4ebc57f0b16272c34886a30fd21ddc3f5876f068e408c6c9818d101245044ab89d693971a445508cdf139526be2c586911512337c4d74a95939e164c2bf86910d461fac3b78aa519d204dc30f900f15292a9634886a30fd61dbc30f89dc939f16442c586911dee273c66f8aa49def164477b85b920f1337e1a38cde9f8b187c60a49078c3e367a480cfc5120e163448049098c3e24227e2c6910d461fac3b7900f026e339c79e4ef78b221a4435187eb0ede3f146738137201e3bda7e2c5910afe414219dc0d3067619b41714fbd997a0b8a7d7d003208918be36d862e9f5b30ec0ab4fa38c3e2d62067c6a50daa033a7cec62116913e6e19a86ca95c7187c5714f9989160a9a7c6c6d50cb5238e09d88e313152abe2d08be69257187c49549dd955e27746c9895e8d970b8c175848b0d953aae3118a1c9a5f28843138b829787187c4874a3184c60cd41e082eb0d0a1b6c2da828123060f9404e8d2f146123a6474903f1d562f0a5d4c68117513a2e36b85ea92af1a6c4ab4a558d5240324f5c6db13d5291607f8a5487930f24888475381da1d4a0f5c4e503d520663578818905f03f441749b39d1618ba44cc515046d126e2d9849a87c31b5c1f045278a62226208fc11f0a4d1afe2d986be837f0bd40df495183e646fa1c2c1ed07090dee0cc837a860b0eb4182445d8b661172427c0fb249d00460f6801083d707b40f5400983e6002240cc6b5103120be271882e8b03213c2c0473d8e7a187c474903f1d562542474c9b311d2085c4f24a2b80aa40d2427ca2b109e163452249db93b6160c2bb89ca9f1302ac13a49618b2615ec4b04f838dae22dc3e0820523810cce05483329c470094055805d2069369e1068dae86030cc471183b302a6098c180830b1a1e098c153875f0112369c069866c9ef3057c4684f738d0214cc2988d7f06e125662c3859312b12e4e21e843b16811d2e045874a81b303645c94f1f84ce01741ba4f0d8d0222645d44f059ac235fc1ba4ba9869635841348d968a7b14f45d44c5b807203a41108c5a9dfb0edc6cb8efc9dff14c43884efd9b7a00cc3884d1b82a233a216ec2dd1a353b660c091cf0a662dca766c03509510906133814d04813b2636f8fea9caf0efc1988b1a98b706ec09281b88f1f3c140c98e5685e30bc43c7489f98b6227a761cf211ef6395c7bf8f2d1dd21dce2ce8772992741e46494e83804609748cd4e7f877e3a0c8eb4afd8d1a2bf26cfcd9f1cfd2c36340856095f32c342c18af89d7708142b44eb580b600e2701c34b1c052bf6347869115f93ace08182e69d6333a40b38e369a5f033c6b88d2f01393ab6083907c9d4b14b42dc8cff1d4307bc67343818eda1ddc1c04e9b8c463daa749c3ed08213a4674182e292a7164c2c389529beb448c0ab43df87be191c6fa4e8f9a7e07bc5b94e8d87860a02745c52d248d3a2628d85131185276e4ed89ce9d0f1a7c8b74e85a05e4072741d07d05cd340e28c851101d108ce06a80e5046530ee801912287c31a741f08602945f28bc5ea4c159a06487461d4a47948e18a460a49458c422512618c6250c3e30c2740d00321c139fe4b5858312a539f62d786bc98f7160c52c489f913e31ea73dc037057139e612885c29cef2fbc6014e738a5e16c42d5c3f3024e16aa737c8d5007139ae027854e874b0e740d383a49cd301541754d6182a63582733c5b91cce152c2a4844503dd399e2dc85311a7e07bc22385509cb7144c07448d591aa152a720c58b0b0e240271bc7cf089a279a6b4c12703a1359606591429ac3052c01c433d84560eb419e81209a1b16bc6864d038afe15c44a94cbb86a2459a4abc6d712ad1e9e3d38af2973b0f5c074423584ce08d259fc6c5215a2eda59ac22b09692c6e1dc8da08c032cf42b1c563167e2c6c5ce8b39166e164448b8627142a0bf41df8b350c023c1a5cec56316362e7459c462f8a5a16d43174b9d8b6a1a1436e8627142a0efc6b2462f8c5e33a258dc56316722cc46b0858b122e08a46b44a378c4e28da562c3bf04dd26761de92168dfb08a468145639c6e2b1459f86fd16722c6c4ce8b370e6e15dc2df862516662cd459785b10ac6111485e46fd8b421bf465d8e41173932ee2da86db19762c1271bce37227d39063128fa1172938de59c86251f422cba59fc5a1167d35961378d649ad31b946b44e298b6a1a9c6e04e23876621b26d0c6df1b4138862db80ce9c3f113c2128fd68dfb1bf458d427384e60f6c1ee863f0daa1f146ec4c398c7e47ea3e2c3430f89168659c8627142a168459c86250d4a30e436a83bf109a2cba70dcdf70e65351e34d8fbe8c030f148ea45a1967a180436a8c390d4a2ce42d08d4717d228a26a3c6250d4a1b5459b8b2f109a092c6a1c57716651c66454871897d30f0c42646019672)))) (q (q (ReplayFast.packedGroup 6 0x386453843bd893a173a1d9c62518510a7e3128c368483170414f88d70b7a31e211fcd4b0112013c1ba40738766443403983bd1fc20a741ba41c5887610f451c407380e60ecc1204073847e0ecc03983bd07da46cc0e28da10d0e0a1c34f8349107a2584883483d93ce109c71b42478d0e279c0a58e99084e091a0e2c07307da1a7c11f86df107a10040e2483d87da08fc36f83b300e60ef43438d0923921a7c1a491b3077a258413f83a087db0ef41d9823f067e368436f841504461a1c3c583bd047e0ecc36f84150456088c5d98073082e103c82583ec896b279c2118e36847f0ecc0e9823e88af1ab435486a7013a481422b4241877a19ec1b7836d00b61aac13184b5067e11944ce423f80e609041a4823f001e46cc41e83b3077a1b74886884d1f9a2d9a120c83d07660ef43438b9b0dba0cfc58a8415081e07fc3a88bc304ee196c28889dd077a1b741d9833f082a20f47188b9b162a1d445e18ff91766103c0ff8baf04823bf413b88ad14c12f0e28c810309ad29862c08e9b14c248da5d9c3bd1b2a209a5cdc3b300e60ef45cd910c975f20f42dc8e30973f03441f6483d867e20f25cdcb9b1be60dba5cdc3d10ad120f6039883d173646cc14281f097370ef436e83b3082a20f4112840f03fe01cc6a4841707da260c18a877b0cb520f61de86dd0766103c20a81ff045e03340398687107a46cc007823f06921a7c5b38fcd02f20e5c29692150eae10bc6d94b678d3e441a41ec073077a1b741d9840f082a07fc4e983ed102622d434d8d6b0b7638c2409c3d1231205f2180d01f006a12b2004c11b0011062e0c5830108e211ec7cb418b9f26398423a8f908313204c0c5883d03122d9a525c4b317a5063e63e8d768317062c0c78a4a96cf3c5c7174b359df635147794a4b9daa11c476b418f832a063c76284711d8d23d647a8a4b0b1223f258ace31099a1f1c32d4ae5806a113a039c3b300e50cb606a86f48603398c2368e6480e70cb403983bd06022714084910c86030cb403983bd06021a9c1408578954b3c7c04c8425135d0c061968ae50b6a0c0458a8da293972a94729430195ca0cb41de899d067e099c180898d015a119414048139c72272c4094b158cf6442a578c6770c01204e4098e3a95cb0cb4039857895c71d042d0496380be11322bcc9630af10c061968073060126be6cb89ae92c73cf44b1485790ae153256fc5b909b52b6e04c849d1df92aae0c98f00954b3d6423a8f5c954318642e1809907992a5602e8df4951301742274a59845632d2196c32d0ae51e2e7e0878a898b1314570432d877a0cb4738497592ea3cd24ffc3db1bb127766c383391afa01041738e9111623afa22bc4dd08ad275e01a802502ad20ce419837493a7034c071822e93a3188c47e446988d21d024e7c0f50439272e23d84711e25182e305840e938b352c044815306e9263636f8b34896b409425a80ac8cef19dc4c68ea31cb9258e4e2858f0aea258a4e2c96f0afa31a24e1cba90e2126d67098e74935f35841b7498d9da611b472c498381ce2c524bac47b1e5d25b67658f8e92c30db41b7805b1f95257e34e8d0c8a7b164c2bd895e8a6f14dc29e8ad2929b2bc42bd8ade86770cec0578e0c91f740946ea80ac8f832b642b88ada8a7b14dc30f8ad087f30b441fc45378a7a14dc697462f8c4e288229ec62f0f8214f43e085370c5e23ec7b547c18a6e1f0454183470d22253481147c18d221a8c3f58a83068e408c09b8b8d12c22dcc28f87c092c318042c68b7c920f16bc71f48b58a6a1a6c2b247c19af617ec5c14537916a241c31785371f421f0439d861f0c4631ec62747c18d221a8c3f5876f0f8227fc62791a113051f0634886a30fd61dbc29685b90a9604dc807908a8a6f22d434889610d461fcc38989070c5e14dc29e87c10dca08241fb861f122914de3178907116a14dc39d8fa30c3e160c5bc45378a6e1a4435187eb0ede14b42dc854b026e403c30f8a8092230d2c48849618c3e2c9a39dc5b90e752556296919e916b28f445a8587181122d631788b5120e255468d907a916b1a4435187eb0ede22d483d86210c3e27148d08a9c8f83092c49c86db0f8124e604b809312d922d634886a30fd6255448389e7127243244b047c18d36236445b86a5116a1f047c1929d1d7525b691a82e692c3092c36d828113661f0404e49578b1a2f524aac61f0c42308c2c68c0892771d6c0dd49398ede340409b900f209d24ae3729025113114f61db853d0cf6343a488c67523f6323430749098b1a15ec63249078ac615ec481c61f16c92406210865a823f163452c4027823e009a29ec687078221b413183351a1e0a1c0a682eb067602ba290c5210a7923ee0a883b710d91cb617c82ea8c5f1cb43178ae5122118be396895512021cb447d862f12da163449d49018e5a23ec4b0893a91f71cb42c5859111f624045d989d3189208343be83c5078e22dc62b490191f616442c9872d0d22240435187f30e26300c65589bf1b4e3042480c72d173d23ee2bf8b670e5b1cb45e185930e5a2b8a41dc61f216d1cb6396883b0c46187c47d483b8b26326c396c903120220ec1e086870d22241c49586a30fd21fcc7d287130c3e251428a872d0db62cfc4ba490392062422495c90112552426480861f207a26d2480c9390d221a8c3f98713121224042c589d1041a) (q (ReplayFast.packedGroup 6 0xf944d987ab048e1e3c33884a1112109360c0824d0597275c544424d830201740e283630d5e1ad4343814b0a8a093405d8089019a034406a83410f563edc32d912f0ad2202a126c073038a0f040c0860106d61aec16587dd065a194432c82a70916093430c8870865b18044da8751065a3eda165c435029601746b08db9088a235c4ba89d0830327740e286bb0d6a215c03981c513ba06041e789d707ca0f04512807306d618041e086bb0d6a2c5429b82bf163e0b2c0c58dfb22e2196c53b8aca8597145428d878f01660b2a58fc6bb0d6a0f442f44b1594c2291a4eec5850303052c58a89e703020714039815307ca0f0435a8b210a6e449c58f892b0f1e2772590cb15038a1aec35a8857038a01cc35d860107ca0f045128549148e14c45304b1fa2560a8c7078088962b071435d896992d215e2565c78f059723f44b9894908760b2a564cf730a95291e5238ac8945f1fdc517844895933e4423b8e608a573e447ca8f4b1d723c8c7b18f3900d614aa496c573084a30cc496902120d12a9635d86b502a2215e7f08856948f11f42378e6294732b1c1e38b1c945f113c33888289453204c2a7499d933a3e4c2398f90933b11bc23c8f9690db10e47bb48079c92201c79742cb9ed23d2c1658eb890af44ac2f7483381ce40ca414c2930779126e5b58acb16410dd6363858706e912563a0820686eb291c312862714710cce33b8207945228ba0e2c1c51a1e19ec3438207050e0dd211fcdc305c5081e0e2886d047e098c8e38d0f069619d4340883306ea126c6b483351ae2081c1858e71054e067c2b242079ae2098c19a88331b023bf41998d0f069621b403983e5115a0acc136827d054e06a40cf82068873267421c8c5086eb071413183351ae20bac46d8f98838b20a403983e5047e20cc34381c511520a1c28a83751dfa1aa404e8537092a2f2c893912508250716414823f0c02071442b896f8d8e161c52341c580e6180411f882910ae11241f28a250c4e07147bb437590ae20cc56d8d9d06ea3bf412f88d78bea128243bcb5f163e0f1c564485782a221da419c2671ab10dd6353837506da053434086750cfe215a414c82910660d6a24dc8d7093600b46de4833905225bc133825f047e20cc56d84a10bea22346de48338d8e20a64b7826704be20cc039823f0d0e14dc353882915b6128433f86710bea0dbc1d38dbd012e024c2e1865109ad20a6039853712de099c12f883307ca08fc512882908921a9c300826704be1a1c2508e190ea23bf425285bb0cae0a740c548298bea36f440ec81d105125be1b6867f0cea19ec340823f06ea20cc4b78aa506b510e621c843d18592a960a688570d8d267621d843d183125be30085810b1a161c3138c4690e314dc1ad48578d0e2b6c647483380e60f9411f8151238e0dbc12f834d1066449c4108f050a4e1b1a410c327104120ce11f8151238e097c039853706de19fc33a867b0d021a1c42b8aa5191d2056107820d178d204e33e8e191a7d202e1e691288b8325bc109892e886b2054438423f8b8208fc0418435053a20ca21ac5c1047e10d408680d500e644743af8457050117062e0807301ae033411686550246202a2e0cb1500e62d9c1ba836f04ce365c33d825f0b8210d43438287102605942b9899d13a1204e1b7834d0cea1a041f2910f102606044ce85610a6e415c8938ec296cf17044eb8a8916ce17044eb8b9b0ae625dc2b44b9b8b82275c5b384350a2625848e786810cea3f8c2b04b6780e618042e089d70e822d9c63b8fe296cf17b421a481383fa204a4e6c6a91cf91706039843514621702448c5371d39170621a85c110ef33741b745c1886a16d4039814b02a622442a48877089a2d9c3ee8429084610942e083ab057227342e7853707ca18044ee91270afa317c7bd49cd87a227344e1c9b50c01170621a85b5029622442a4887700e61a1c2e08ed90246336429b89dc91231a0477f45c1829610d42da80730d0e279c43b88910246336429b85c091231eac36d89b290ef11144e1480788e23cc221ac073046210d406680d9047e201c80088718caa08c44058e0b10ee21c444848078caa024c04a8483003233944034435962a10d25b3d0c31ce510d62c2843506ea0dbc42b82670d0219d46cb84230ac215e221ac153029610d45cd825f1afe34fc5b34b9b886a054c1b686811b2e2d9e67f8a3c93a314dc4e84435886a2c561318f9a961b042c1754a619fc637ec3a880e71cf110d621a8584933b00d42fa815706de19d4250842b161910d64ce829d086925d62c9858f18c1193e32785ac893b25d47244435933a097c13389af0bea01cc118860114c21284552849d016a097c2fa84a1085612740398601006a099c69f843501a60d0415c81150ca22a8221ac3e50246006421a44a1a26216b221ac5f5086a062c250851c94c317d401a817d01c6034407282b9077a173c3a8851d154a1d021f9c0350b6212941f9499d933a16124e2c0e30572186413e8653054d26761b68375069635844ce867f0cea1a043538687191e128424e85790d0e0db4340867f0cea1a9c6478fc306ea04a43008a6101a22712530c17d1d3127161b6834b0d0e1a0433f86750d4e323c55289c50a3a19da4e8c9d112f127764bc8621129126762528e7291af126c2d98d99007120f68a38c848b8323f4314894887db) (ReplayFast.packedGroup 6 0x104e80d85a686e334f4149c0730a6e215c149801900e614dc36a863f0756357c1b8836d0d76104c0a9814b154218743c786590bca1e042bc478f8cb644ac15344138a6e355c2b94293803201cc29b8d890756104c14981511ee6357c8dd836e8827006403984128527006403985371b121b5431f86a507561a1c43688710526008c0198037069617dc550871106e216b415b86bb102a39c4517882085270eac039853710da00646c4863f0f1e0dc40a68147154200e414983750c0121c600c80731a3239c2436c0730a6e215e00c825f0daa18fc4058d410ce21822410c8fb1131205636a84a71dda0394459480b8c76073a3c7c6750cfe357239bc0d701b238640bf91608e5346ec80c470b86920e740398ce3228a1c2a29dc53b04f23d0c129470b87421bd646982a68de31aec35786a10bf200e4341854522e91a862228c2b15be29a4622465d8ce62bfc8e943ab80e60ea429b83ab0cba0ea400c86d50c7e01cc3438d190b6a336410683671a6a19cc338854f1a8216b43ee90eb22a1197603983a90a6e0eac1d480190daa18fc35280730cba21342dc83670a9619cc304465d8daa18fc69a86710542196c8de902f0a3a034c4ae45438b6223aa1d5c073075214dc00c83b70756355c32144139aae14da1d5c073075214dc00c863f076e1e0c2b9420d8a2a390a00cc3ab00e608342a180b5076e006451888770b1218021d5c073144a08362a1807307ca02d41db8687041a197413183c1066a0bac3af8413050e1bc21d3c3ab074d1976106827197e22e12106c5430db602d41db80730a6e1a9c1068e210c02164c379420d8cba02d41db820d04e2244c58b899912164212138c92904e226b2106c0b5076e150c32e86a10dea2c14104820d0dca18944cf46f5934e083458246a191e6189c491465d80e62cac03985370d4e150c36d86a11c421972350c073164e189c50945438a862dfc2a180b5076e24842c986008a8702d42a183b7124e163c30045c18c4a2e9a2a1c58d0c0112165c0914b164910d631282478c4e28ea10bc815048e085c4f443aba0de41621d3d06f193d0d8664a8b1119422f244f68c830b7e1cda1a6c52d19fe358478c42518ad215ca126ccd109a9091e4978815136d08de6078bdb090e2fea0fac62b0ba50716312894a83171d443e385ac830b0f0417541818b8223b20a0c5b904dd02d60e2818104a21aec1e08247031644940428087016a038e28a8237244e1bd205ac1c5078201cc1238a250c020f94224824d048e11240c582a3053a06040e283c1224a094405a8073144a18040c383e506aa0bfc0fa865106c20dc433f834b069a186415c80e3030a073439482090282180421c84850b0e1df44a643618d761ad47f085e883eb0f944ce418b838a091c0c08251016a1a8403983e50c020f0451283ab0a2a21c41e086af0d0e0bfc0c581f5086a099c1b08a2e83eb1abc3438363074d02d60e2807307ca0f040c0825103ea3e841238a25030e02d414e887105fe0cb46f9837082833ae47a58f6f1e463bc41668140865b067c2b440b58c021ad422480b5148e0bfc59685371fc610e401b80311d72398415f842110de03b47b48f6f0e020bbc163908084a307141e0807310e201cc0e283c1048e0cb4512860104a206041f286af0d0e0bfc21a826706c228bc14e8a46886b1a1c1b886810cea19fc1a5834d105238646478039093202144e28421054e122c2a1827c865b01cc0e283c110e2091c03981c50c0206041968fe1033e0f04892836b144a05341b1825109620f94357868705fe28bc6db8d69086914ae3138580886b267414886510a562adc2378cb0865b01cc0e283c1048e28940c0814d06c60f9435786870c0221c417f8a2f148d09460e283c1147a10d40e28181065a0a741b8834d010e02141e08073048e1804512844907ca0942196c1c5078210d403982470c022894224818107ca1ad419681bb036e291c1198e051d0a4a8c17f86558c9a196a21ac1c5048e01cc0c083e50782051c0a684490c020eac0438a25147a094617f899d0a3a036c07384f50c82094428243ab838a0f04123807307ca11243008a25148e28f417fc75114c200dc46b42478302091c1d588a905fd0eae123818102a201cc1d58435053a0dc221ac3e50cfe3c3470c8537224e20821d5c073038a06040a886bb15920cb632a83270361091e0c08151038a1aec3c781510aa1060621a832d048e07141e0880b0a2a060489280531c3d06060c0832d101614544548073038a0f0421a82470d761ad437283ab18ee1c2c7eb8425089e008c010826704fa0dc415386810cea19fc21089c51259202e2c2843583020cb40e286bb086a22a45644435848e060419684470a4e10d406e829d019a365c1b8443580e607140c086bb086a2b223c7c5c715910cb61238181038a1aec2e38ac90891091e1238073038a0f941e086010b0a2894196851524021d444ce432d944a161419691250c020f9414e82a30f1e3ae47a58f6f059a23d23c7c601172625ba196c601144a0f945238751165a3f8c01b88d7049b14dc43640b594ee2f0405a865b031600946fd42478302071435d8550830307140c082cb049a2a940e286b5030209341b183c10d761abc039860100ba091c01b87dd0a2a23ec6ed89b4848f052c02e86871b72091c3508427089a22a401c4247944a))) (q (ReplayFast.packedGroup 6 0x2d40bd912b07490d8e21c843e86771a9c90a868304f2204a071c0e306c60e2c0a68185094a098c1e08d0f06960cea252c0ad14c6038e0c282b701c6343a234c4fd0c110dce33e85f5089a153a1b2c0531b710d8e1b98349030a0e2c1b283631f360ada1c5c0ad030a318a1b9c0ad030a343c36343678a723eba1afcecd15810616252837306ce0614150829b0752006435283b70d0e11a434d835f1cd23eb21afc3a900320d7c343852d208a1b541c58fd488d312941b98367054a0a8414d83a900320edc23485a105d60be429a4469894a0dcc1b382a505420a6c1d4801902a6033c2d0854705d602bc17c80d508d114d64eb8ffd08ce1d021b9c18505360ea400c86d5094a0f046b8891106e514663ee84270bf112960c28495815a0d6a232c6d5208e1ee20d9c1ff0c050616150829b056e06141d4801903660be41d5c63f1f1906ce14d82b707820ea40d9801886eb18fc36a865b1e1616b215bc0ad0d8d09fe30c85c30bea129a056c27f015a01cc0e485371a9e006213fc0ad00e6072429b80190782098c13f863f0daa0cd4396865a852716a4370427f80e602b40e4853700320f0413181b386e6038e33a8d3481b71e1c76d40ad856e0a4c1a483ab00e609fc0718375015a00bc01880d701b617e46b28dc6815b1cec2dc869f06921a1c0d98153029602b48958a69074a00dc222823509b623246f38659050a11941ce43a5807235fc13c8494815b06cc0a58153074a16e434f834900e605ec01b8445046a137446480ad050a1086899839c82f71a7c1a4807300721c4413c86b5073a05ec1d041b38a4e06ca1d2c5b90d3e0d2434386a507be1b543ec8a4f0a863a044268f4d01d2108468184d9188a44940538445007235fc4a74375856e09fc7d0923111bd06ce343901919c61abc7408d7e81c709fc14983ab01c616e47cf834900e63cf40a88ce30e520dd4339853301ae0c9c0d98283074a03642d0857b0b1a22e21bacf730e5108d6343815302961bc2071c27f056e0a4c73885b70dca0dd41138235015a038a24ac659054d09fe15b8a3c82f705ec5d641b184be01cc34381f903e205dc13d827f0506448423281b11d020c221bacfc5172d0c5e18b81ae86131a7c1a480730d0e08d40fc817701b229c41848039085e15aa1b8c79f08662dc215bc2b706e20a4c1d5837507db0a141f6437586ea125415b826704be0dc414983ab00e6146440983f302961ca21f9c7370de90dd615b825f06e2099c29a829307560dd41f684950d4e0fcc252836b05023cf229ac3ab05260dc415b83750a320fb6133825f0d4e0d2403986870d3e0fb41d0839d0bea05e406c8d7e8a3312542b944a5a0321aec5144495856e099c12f829307561254252837105260adc1d5826704be01cc142816f06d6051c56d86f509420364037416fa0321aec3c086f502de32ec8b2839b0ce244cc101863b04da1862252c293056e099c12f83ab066612560a8843190261ca21f9c44d23c636e446b4135869201cc0fc81f102ee187413d81470a72406c09a4375850a0ada199c375040d0ade1b886a705260d241d5868719c6232435d85ab06660adc34f83cf02a6052c35085c9012e024c04c8aa10ca213621e7c69f069223246718687079e104c25284310ca20f3c34f86bb0d4e0fcc04c861114e22a5485c443184f618642e188290a3237dc17f817b1fe90ade19985ab0526232435d86b506920eac671837100e610c40a9814b0e6e0adc37a83cd04f2094c24a8ee30ca61944297c2a7224a136224ac78f0cb2179479e4431866616ac14983ab0596338a1f9c6bb0d4e136462280550fed0b2e165892b0c850cce14983ab19c60d2435384950666054c0a58dc7103a0f32199c293092a1a7c2d588c90d6a0d241d58ce306e201cc1e789d7094a104c1f984310a5e1944320867d13ae0f3c252853519ea234c7f189d723160cca29acbad248633da297c5c3070e20a2218c6a70f4a128430c86410861104e1a483a122d61c2a1f9c6bb0a6a09ec209885719e90ade671814b02a60f3446486bb069201cc29783f31ac209e412982b71041125614983ab19c612540a5815300e60dc42d58737079a0d2446486bb0d4e14ec01b8279242a19cc70e482188260e6c59488d08a770a4c1d58ce3092a052c0a9807306e216ac39b83cd11921aec40980392062128224ac5ab0526232435d83490756338c1b88073079e275c252918b0a760084027882104f6125432886190b860e1c33e841322c2215e59485a690432bcc15386710ca6186224ac829219a125229dc3ab0526338c2d583cf094a275c46488210a760e1c32885c28a771aec35a853a90531ad46c148218526232435d83ab19c616ac90181568b570a4c46486bb0756338c1a4837100e61a1c11a8151028e05cc30e85ab0fff1e041e686f5105209e412987ff102b145473847ff8ffe3b8c2278c448fff1aec35a86a70cb6231451784dc8f0300c422791748deb0f3441480388c3b08d4353834900e61a1c0fc81f101b209e41e68a708b570dc41d5868700e60a4c1a48ce311921aec11a8151028e05cc35a85ab006e17dc29d838719f916ae1d5829319c6232435d823502a2051c35a84a51542194429dc5e51ce1129630e863b21d61bd41cd41738ffe0f3429d86730b561294251803904f2094c15b84130736234c0b98421054d) (q (ReplayFast.packedGroup 6 0x189401381c50db609242c38147183509262d08bdc848f1a7436b8ca6846b04fc1ae85fd20290716312899f07ce1fac18d876f14f22d0482f8b93165d051e34e8ca6804f051c3128027038a2d4408f8ac7133e1a4435187f30e2614dc0678b46838b047c5d1858d1729051e08f8537004e18945a8863f1a321e0c57e80190d461fa453c8ac716962d147088b42804f047c00c8147030e189453c8a3914ce1fec27983e70fe61c4c3f487770fd61dbc3458ac716962c7442f885d068e37941c18e250be21a5c5db8b0504b6095c0f48026828f047c00c83bb0c4a2f8419a86cb04960d3208fc11f038a047c11a8247028e2fda123c3bf048d071644a81c4846b08d40a38bfe848f1b641da83b9061d051e1238331023e1b6411a91d71dce09241dc8e451e7a051c342869b0a5a04d20a3c6d90c7e051c1598107205e386a103c4a3052507161c88a3c823f071411a811f12ae308a08fc235038a047c199824907720fb208fc235038a18a408f8206838b08d4160824704920ee41d9859103890b0611a824704920eb41dc83e70fd60ccc3b780190c4a187c1604333846a09241dc83ad1dce475c199833b05660f3c6788f3c84933b9c46d91d7067e38cc36983f3054e0b14124839c848f091c2c68206848f189411a8246866708d446f8411077208d4738843302ee0ccc7738e3311b60b140db4433846a0ee436e852b077e0ed41874411846a10cc6cf43d39c823c4211ac23507a62fdc11a8be107a70cfc1d686df1b0e475c1df8def1c66263474183d71afa452413685131d7d0c3e19883bf1dce3a0c46d860a85bb16d404491df009e336a11ac33f0842361c8eb83bf1dce395c7cd8235061e0b7432885ec861f361c36f84951d7d08d672b83bf067e1b7c265862b0ca20c3c20885ef078a16d45338234861f0c3c36f8223045631740578c7f09fe00841e944cb9cae0efc6c3833f1d7e27ac28980af004200947f184cb00160c34744828104a1132e28983bf228646c414083d387a60942252c54b11aa15248f18154894327ac45f8513181512564f585131ba6185a0a0c685028110fe36e87c488731aec40c43bd8bea0ef2144c53119fd031635380cb01ca1a946b980c50512416c0e940c381fa030a21ac3391cfd09ce6c482728867189448c858b168110c62968de088432f845fb441f844a0482209c43516f10fce71986d31fca040c6be43ed99260fb42c8894487db16444b843cf858a0ac45cf91b0879b1a1471443b78c4a29e21d7c6dd04dd0d4e1a98c2a814703cc051425380aa094a1d4cc671ced0e962968a6c874735b41b843a1826a3ef209ec13d11cd0e7642481b684330cfc10c436b86d615dc2c68bf286d70dac603436f8a5a339c46a836e86eb274c7f2877b0ca90dc667487cf0a5a0dbe743815486db0ebc6d04219845208621b5c57b18d50d364a18593179d0d2e198800a86771b741df83391dce475c1598bf90f7e1d6c06881471d250c26621803885bb088c52c42cb845609b2160ca83138e2bb46c98946857313e4676426184c2163454842678e5621ba131c2f307e21da2130caad0af62a4a12fc221044e09b2129c23f0562034c160424d8db6273211ac95917ce162c49f41f983ee107a0f8c0350066128430c838717320ae20e4c427029906c6328874082f73ab4903417387462f042f7416f92ce121c4a4415389f2185a0a6c2451565052e325864901d1015e02b82dc828f18fc45f41358d4a093c6a9411781a60cac1868e9105ce134432d408181020f041b68261135d038e483865d1a19036664a89ed04262f22067c21319820fda05ac9e913aa15b44ef40ad80b2383203bc50f1fad006607180730d0e033c00c81c907520d2405680d9026a045c12f826700ee0dbc05a81f103f206c413d904307d102d600c834907520dbc34f8285016901de35786bb1d021e0403b411780321a7c1a483a901c61a1c67188c908261abc35d827906e2045c7d689d704c504d6067801901b202b41d481c901c604d41f683ce81b3036406783090031036605680e30d0e1a9c06c814706d60a1c738414781b202b40718073019e00640e4834907521a1c46486bb0296051c0a681730ffd052e05680cf003203640e482cb01c5036605680e3019e00641d481c900e6338c12f82670ae60a140b740ad819e0064129824d015a052c46482850032232412f869f01c60d241d48073073a03641a6414b82a6052c071873b00321a7c0e4834907521a1c35782350d4200bc0bd40ad849a054c0a580e304a61cec06780190d3e07241a483a9015a1a1c6d2833a849b0934129c0cf0032094c184c1c90929094e06780190392038c2dc8349075201cc184814b02a6054439b83f3079a00dc12f827904a61c4435a834b0f1e196463f85788697194430a86530a5d0c2606780190752338c12f8267086109c68ac8c1284c70174515411786120062067c0e3019e1b5413882630782343c6b88335022e19d433f834b1aa60dd4175438b8daa18fc6c48d031201093678c80e280ef1aec53880390dea10cc2148076819f1a940718687076e09c413183c10daa033c6b88335109a0bac4588e030996134c61c824c84e302b413842838506108404442b7819a02220c2c283073502d605a834908260e841b5896081c7061407180b503920ada184c14706110cee1e6833a82f7) (ReplayFast.packedGroup 6 0x135e5dc8f1b17721de476744d18d760b8426d44cb877e100424d44a382ce37f224dceb31d21091612283b68623323417341438622050a219c69f08650e0e1a88382892b03a428987b8890b27bc55e813f18a507c66818eef09ad00160028787059a3b920a7c985027223f2037c2ff067e053c36f833d04da0fcc32d827b0a2a0e6c57b806f16162ca40bf91d303e110ce1a8916c882333e4801817e87ef059c293420f94be23f4107898487e703a413690671cf10d161a7834486e300641b843ed8cfa1a043d343e98fce11342a643cfa29231621e5c4630ed6136a1dbc24f047d0d1612e834484e309c465143b380b609aa192c34f06490e8683f8026870714e452b436b82ee4704813435792122fb2030c08500c1053e11191b680c302ac0a7844700c1050e1f4814286771a045384333812e2ef218cc2e306160a9a187d04120a50ace14d86d2851719bc77c427387ba0f6c36e8dd31bb219c48de41cb8c3e2b4a060c019018106fe21b85fe81830acc139853701820a2c18c81bf1aae2bf418783330d461fcc38981cb06760d1c5c680cf0d461fac4d185fb1af614944d0433b84e614dc159828b15fa0ccc35187f30e26033c4ca41cb84e614dc159828b1aae2bf431f86d50d461fac3b781cb0b722b0c1a38b8d0bf635ec19a901710aa130c399433395fa1a8c3f48acf16da2d8c7088b7a861f09cc29b80c1056606fc6ab8afd14fe29d435187f313121c4c06741bf8daa1b9428a81cf1a9a2152060c2b304e60c64060833b06d60d5c2dc81bf15ae1a447368b8d068e1a8c09b85fb0fd635ec5bb8ce70a4a2daa0dfc273058614dc15984b10d160f9c3f587e90fe21c947d286f707060ccc361862b127a0e84187821319123c0c1e383cb0d82177c42381be874312ac3fd85770b2216fc4ec88e7103e3a92199c3e70fd61a2c1598273158639b45c68347026e17ec1998d7a87070f9c3f9871304e612143fd8a6709e62c941fa83f701f60bd40f683230ec621d4439871686d729cc35187e91f4a29d453f8a8706d64554187436b8956261c8bb898e86af030489f433b84e60acc29b849f0fca0acc13985370182174473841f583ea1b12060c0c106320acc139853721ba1a8c3f48fa50d4e1b6c426824b0152158c19d8fed0c560d5c2bd8b6a86af434c24d8a668677437435187f30e261fa47d282b30a2a1b6c1398acd16462cfc5bb41cb8d461fa43f582730a42072c3e08b8d0bfa17ec1ab41cb9762322c56c40c18ac61b6c15982730a2a0c6419a865b0c56161c43b8a6716bd02a645485150db616dc24f83831ffe136402c80a905be0b6c32d80c10a0a072c1364319856609cc29b833b0daa0c64295833b056609cc29b86d50c7e145432d8147115a1684233820d069b0a8c4da433b85660d341db85b90676189c501836b14210cee1db83b3069a189c13986a30fe61c4c1e787e905660cec7368b8d068e04dc2fd83a0879f27cc4be89f7216627ea1dbc34d0a550ece3458691079d0e8633183338a3e1f9a18cc3c3028109ce00c861f06660acc13983190b720e843428fe917210e8618c868504e60acc2dc83bf075d0c6613983b306323dac56986910742389218cc2b31a520acc18c833315f21a4419986a30fd61dbc5af8af92342167a1d9c27315060acc1998d29150d0c666c3851506323afa139c3b3076e0d3431782b307da09cc31f86730ce216b484784c3233d0fb615985b906660f3c1b5ce6d026e339c1b543b387660fb43138a490b0629721f6c82706660acc31383ed0c7e10fc20b8a4287db28fc52643cf8c4e28421dbc62713e90ece15985b70a2a3b241d9862711ba39b4478858b14110ece31388ef0b1627e21cec3bf0dbe3eac68243338c3e00641a6833315060e7415983e70fd61dbc56991a1201e04dc5ad85b916fa339c5f743a19cae2c221cec33313510d367d082b2866700641a682b30dba0efc353884d066644fa1c1ca550cd633521a6c62706660acc1f387eb0ede1a2c4fa833b171a0d1c80785fb1af604dc28f87e70b010cee506858d140d0cce15988a90a2a423c18cc2cb0dc90c3e1098b048567006415942cb84460b2a160cd871d7e1b4c719864104560102159c625076e009c12a8b8d158d0a4e3ee91c484b712046d84027804e09245a4425396f215dc5b24249823e009c5b2857b1671047e00c811f004e18845c1411f8492094c12d811f004e35b45ff411f9aae009c08f82931626325c4f78213122a1df2149c027023e0f9c3f98713134e2de448a877084b7094c08f86a7038a0a02129c02716b2009c2c38b388493047c0138b26838b092c1e141478c7e1e0a04dc2531c19009e00c81c5028e1a1431280270c3e026c1248a3d115630d436a869d04b63074296824b149e1f641d0425b8aee3092124c09b004e34f43128b508137187c0e281470c4a009c08f83e7133e1fa43f887f31f4a1bdc3898a17169a29e404d85b10d162c7442e885f168e2d141098f030ee2482c7e883cb037f16340df409b90c20f9c3f587250d162c745a382131e060c6404d81e38aee2d0a04dc24b05c60bac15a809b0e7e078c09c86f2838b18944d88625028e16d43428a1719b2092c5a1857b165d051e00c81470c4a2d042c18b46828f18940a381c50c3e305c2c38248838b051c31283e70fd60c6c3b7861f1506305c11a89c6828f))))) (q (q (q (ReplayFast.packedGroup 6 0x18540f284a9006e0cba0f2c1011ca6027c15d8f5c8003027c7ae8f5f09ca00040f28f5b0856103c7538101020a394c7a882f505de028c7b08f4f0f62243463982bb89920aea207cf5f013e3d74272840f0e1e1b9c051440f9ebe00040f28f5b085603342078e53021604247a88f2905ea0bbc7b08f4f121a18542588ff3101a34cc2d98f411dc2480c1218eb4881f027c7ae84e50a42028c3d882f398e6223a0f2c09f1eba139429081e50f621ebc6398bfd05e63d44082810f02163a9c7948e53007a00a2179c09f1eba0bcc7aa840f09fe3d5a207c8bd0b36167489b8f1c8577058c7ab41e58a42027c7ae80eb0a0e12dc753810524fa3d42000c09f1eba3d7c27280011d4e040408180a31ca63ca404f8f5d0a4203ac0cd800380ca1ec43d68c730022000c03d40a38a42027c7ae807d81d61432000c09f1eba3d7c272852101d6022c0008f0100ce07dc38b871b0f5a1bb428384b1096e3d6c7e1859b0aae1732000c09f1eba3d7c272852101d6035406980cd00023ca408492a31ca63d4401e81e500f90036729803d013e3d7427285210d290006045809f1eba3d7c272852101a6103c2a985ef0e2a00440328001001a394c0858f5108c63d6c25b80a3091e0b0c16682c70c0a3d0415d8f4e8bdf148404f8f5d01d61eb428384b70a47118c7ad440f9ebe07b4045809f1eba139429080eb0a461c5c87b87ad0b36141c25884b7081d148e1048521013e17b44504521813e3d7423c8f5708e63d6427fc0d51f6d103e7e18f5a86f732e478e409f813e0a363288f60813f03ac089810d020e3a9c0888f29081e3d5c729803d08fa00a414686fb0e0e3d4427f8f1d03ae1d4c04f837b1e9e0b0c770805b0b6113fe37c81131ea20bd40868e5300ca041c753808b02223ca407584ff109e1c5c7aa81e9063f3c040968cb8851b1c0486586fb0e0e31cc7a882f51ca601947a0828d059a0c7c1058df109ff13cc7af440f82263d4417a810d1ca601940838ea7007a022c0888f2901d63ee47ac84f108ee00a437c871707d707b47af43d399f63b821bed09f081d032e471922e818b19ec33786a50696002c06583e5018a0a848b143698a6e2e3a1adc523027e1f0a18dc4170c7e10fa0d8c3ad1a2504ee55380c110c5036e89380c11229026618d85208083006432981b102761b6c2f28fa101b6009c12a8c7f0bda010431f809904be0f4c79285fa81331aec04b801f013236543e8404180820df4329835b036204ec2f68fa10db6179406d80270b9216bc63f8ae7166a2f342c5857112622ccc1148ccf0a6d01061be85ed0db63e8406d8027053a31fc0ac8aa9198a0da40ce805b045246541138033005a316c020826d06260e6c29b437d86b606c409d85ed1f421b6c2f280db004e17242d78c7f09fe13f4320837d166a0da4428437d804e09545468bcd17a22f645eb858b0ae2148c2f9893116662c647b88adc86b73e8436d8c7f089106c636d8fa118fe11242f68fa10db6179406d8027053a31fc0d88d510b5e3f0c2c384ff0b92095414d88511532164c5c68941199e2ba209dc6db18fe04ec41c889d027e206a09dcfa10db631fc4dc85ed0c420d6c4c58a8f1506097c09d435b86b626ec5f1813904be24ca1adc13f11c6097c4df40db81b6095436d85e50b5e31fc7d0836307d60df44e48c2106b630621bec62506f90fae1be8fa124410df655d86db18fe036c12a85e50b5e3e841b189ed190631441adc523027e0df206dc6531f421b6c63f85ed01b634741b1844906b606c46fd803115523bd4431825f074d0d6e1528f8481b73e8436d8c7f1a3a0d8c224847f08e6036c3a082a51f01036e7d085ed1bf600943ac86db0bca37ec01280310b5e3e847e18c7f06c6112435d82eb01b60fac72891191859036e2f681090112097c1ad4005800a036a1f9c02323e50c6e23f84771f2d0c1601c8a35223509ae08d806f8b3a2542017c33f005e01bc1eb83d5075a09ac1df82c1131a396a135c3ad005e01bc1eb83d50dbe0fcc4c6851b04561aec2f7402f803200bc00f833f1b3609ac4548027111908661ea8e8880df01bc10c83ad003209ec04b802d0132035c0bf91610b9d01be1d686df1bde0c1418d806e860b0eb40bb8229060a06e218dc019005e0eb436f8def003e09ac0168371101205546ce8edf004e20c211ac31b0ede08d215bc01f056d17fe7d885e48bfb1dec8a68f6701bd17ee35183e70d1a303205ac9db0169177e0bf8da902f91726081907c815b017c056452f8a5e227c63845b18486006413545ab8772344a2d4c46323f2444426a459f87ca02722c8c0d301a20f8a047c0f1011d15b627084b30e99150e78c8bf88a771c5445e44efa10e425c2ad84ef243200aa29acc2f15d60f1c5d2452f913e20f2295cec10a5606340cb8e348a573b045e28e268a43398c2398e648a3f0084572450f81a6214a26bce1709ae11d474b450582ca07f40bf8021006a04c41f4844e892b0494091441592da397a1f6cff705710cf633983ec85731acc6c2427b84f615e415c83ad0dbe0f5c1ea833f082a1aec8058494857315e413d83d707aa08ac15c85b50ae509ee1d68cf30af2088c19e83ad04f60224010817f05220e6a13dc57904460cfc36f83ad1bde0cf40e3827b07360a9c0bf8033004209aa13dc27b057303a415c8513211d136e04480dd1cd5) (q (ReplayFast.packedGroup 6 0x32156c07116a61c0c37386ff0da216542b685530a45099e0708f5d04723d640368f01033a019c7f08f2901fa17740f488a5055a3d5c133842b0512292c7ad42ad81c23d7411c8f5900da3c040ce8fe11e52177445281e901fa019c2118267854637ec7a88f61148a139c17a8c86833b019c000847908fe3d5c729829d05461f1c7f08f411ea23d8479480ff09ce0bd42ee81e90e963a9c5fc84b109920aa40488f5a80db03847ae800100da11e423f8f571ca615142a3819f09b501b60708f5d04723d647af85d700e224dc0cf819d1ca601b4231419d9eb63d7c3f28bf51ea64042036c0e11eba11fc29f80710aa63d7c2eb89370b2a0674368806d1e51090e2298568847308e4229856901c23d7400182390aa603847ae84730a7e01c449b8595033e1b447038e52847303847ae810b88e6042a0cbc2b11d4d06360cb8f0081c30004070818d1eae08e47ad841b0fc63d7c7ac853f00e211bc2aa838f166610c4794423981c2000457041f39326165a0c6c0e100021f8c7ac806b00ba01c4817850f0a3a37dc26f84f91ebe3d6c7b085550cb238b47a88ea705ea043c7298fe103320a747948f011e8207a43a540e181c23d647dc818c83d73d040388e530cb23d440cac2cd04cd06366c78d91233e19cc340852d251d0386144818d032a3ca429f807109863d6c20e80e10332394c23b81e48333067c05d410f88ee0662070c4c31eb613a426780e11d4e0654794806b096214fc0008f010ab207ac0f98477021d07ce7948f0100e205240dc829d05463d047a8880d0e121c1486a884f023a0dec7aa41eb883a01c40f2c38f1ebd065e08e8f1c832b01c40ca84cf0a8a130c7538f5b032e3f840ce8e531e02066e23b85590333172c449419780e2000405d8e5308ee08bc2d081fb03fa24fc4688f5f1f7617120cac0711eae467c85e852d05ee378c7af8f1d1e02155c3c28822831b3d5c4aa862d1eb211bc085cb33011f15547af40718002061c0478f2900e2394c55581fd045e023c79480711ca62aac0cc8ee11bc600040c381fd024a08b40398ab48203006413d818280e301c47ae81870176023c79481010bc2042c2a8804f0032058a085c0711eba061c8958ee10032032e065859310c504060388f5d030e02ec0478f291b1e36440808ee1009e0064085816382b20554095854882171aec3c5823103fe4402080c08f1e5206347e78f0080e304040c3875f0202023c79481631dc2409402a82c51ca601c40c38001032a07f44438fcd073a08ba038c101011e3ca40008d8f1b22042c0c382c5204a134c03881fd155506565558e528207000406e4101820604047ab818700022aac087c0dd1ca5040e0818187011e3ca40fe817f005a060c000801904f608b2085c1991dc1040e0478f2903fa061c000810302fa1eac0108ee10332022472941038206042c08741638332394a087cee1011e3ca40fe81870002363c6c8877f045a33a40078863052e116c013410b8866023c79481fd020604047ab818700020174116815508020d2430d410382023d5c0c3800101ba04047ab8019011e3ca472982a700be2aac0cc8ff11dc1040675380f3030e000425e810108da11ec7ac8e53053a02241518f41004a3d44166880d1bf61c347b090cb05ea0c8a080cea70202394c25e80f301d634dc0b141019d4e040c01280511e8212f41518f51101a1c3c37385091ec237ec0804103830e00040444101907e3d62075c4e51ebd023e075808e809312f402440eb81d6065c77040eb8336394c0c3804f024a030e00c8154814700640ac409f9eb60244427408f83223c0203ec01902b901b637f908880272ca4780401189c23d6a000c001013e00367ae80038bae3d7a000cf5f00023d640018ea700da3ca40848011001a3d6a008c1091ca600f4008809f1eba139429087cd021e3d440848e53011601ac04f8f5d09ca148407580d501a203346c784b1097a01f46e88f571e9e10946fc82ef09521814047875d21a21d84639915f1bd6224c00981f31e02061c02f8f1d025a177a047c2c705de01ac1568d1f04723d046f682f3011e07cc0fb8f1d025a3c02036c08b00d6027c7ae85210186004404f8f5d09ca14840368e5302163d441778f4f01461ec43d790f117fa1c1c0808f5b083a12dc8d38337091a156c78e859b1ea63c02080c09f1eba01f44068f4104860cba03ec4b1097a24342128f5680db027c7ae84e50a4203ac03687b1097e141a036c03d0a4231cc01440119ec200447a8810b1ca6043c794806b0a42027c7ae80d100da38f43d887ad18e601f43e488930c6a07ac0c3860d032a154c1e9407d8a4203448788c7308be232c44985531e02061c0ca83d280db3ca4045809f1eba14840614011811601ac04f8f5d09ca148407582f5148a1eb438b806d0f1207dc7aa831f1e39000e0008f591ebe000c7ad81011ca6027c7ae8f5f0a4201f40088f5680fb1394021911680233d6c04881031e5204147a8806b013e3d7429080111e9e0bbc061401180b2040404f8f5d0022004c16c85b08027394c9448f408007000c008c7030dce0042001c09f1eba139429080eb00061432008c521013e3d74272807c8007040c79481011ca601ac04f8f5d09ca148407587b10f5a43c40f2801100061e2400981870c1a3c7422c85530f5107960828f5101aa0bd41778f611e9e) (ReplayFast.packedGroup 6 0x131c7af80450b46236c5e08e53002a03dc07a8f511e52101c16f8fc11c9901160218f0b1d4d010e0218f2900f23d7a021c043090201d47af40438ea200347ac80451eae010c7ae8473010101167ac809f1e0215640068ee1083211bc02280811c0213c4146409f801a3b84038800103fa068c044802100a605fc7ab8cf1222901162a080450f321b34260844081033d640068ee100e23d7400b80f303b23c7403e8f011ebe175c27184ef190101f60fd8fd91f9e04b49048cec80f3120403a800d1dc201c407781ed03b6176400b821b00861d247ab90f110461d447ac40759ca603b400a406d80da3ca40008d8f098e3f0c27d84630a3a453436d824d049605ca036c42b01ea3ed472940159eb600347708e53007e01c400a816d1eb90056729800109ea005428e800d1dc200fc03884b1098e130c7538f5708fa01ec11c86f903b2421c78e801390fa004a00ac5d5001a3b84729803f00e201e437c86ff212e1b4402e8f5708fa150441180150b29018e2e5807a80bb394c02e8f4100e2000432c85150ca23d447b080f705ea484438090cb22260c8c75382c301610176006800100be144c28a80490892171c3ee8e088093133428e85b50891005e7ae80f3001a3b84022807100ba3d5c23c85410fda01243848017019101767ae80f3001a3b84022805d1eb612dc27080a10e1e1b9c001850a80bb1d4402e810b1eb901767ae8f5909c60034770804500ba3ca40388f5f0ad2175c9148e530346040a02ec0f300e2177446387b30d9e0fac10d4047801a3b848cb87270e0e12ec6994043884a014c03140159eb2154c9414007801a3b840388001002a0fc41318ea7043a0b0c003809f0e89004600884230086014c22740439eba004421184631eb6010c72980f9001a3b8401f85d500e23f4c3d187b0808712c425b844b00b23a9a01ecb53208215b2008c0111e023d5c7ae8479001a3b842a082bb17bd00460068ee11eae150403885ed03fa00447ec81a3101e0402008cf571eba11e40068ee10a8217541568e52801b00340088f5700863c0401e8f5d008e234c72980eb00b9011e4f38de30bd900f601e8f5909ee011c01e8fe31eb1011e01e8f59002200342168d0505dd010e0088f5700e2011c0938f1d00da01d47298043031a1be484382bb023901d60238075001a00440958d05014606a42f64075808e00d401e8fb51eb101b601a803d1eb200447ab8479058d011e01e8f5900223d5c006804708f211f47ae8e53009e00640ae85b513ce1524298862c808f058401e8f59002200346c78d91008e3c7403680751ca6013c00c815d0b6a279c2a486730d024a3c2f640759e5200447ab800d0baa01c40008075005206e437f86cf03ce3a9c049805521760ac40ab815505122ea4040406d9ebe011c78e800d0baa01c42ab88a30e5e3f7437486ff0b2a14fc0368e530352028a036c0111eae003403880011b222d4c4498f5d1d4e178c85d82b11c4248ea023caff1ebe07dc2ab816100223d5c00685d500e23ca40238e530372010c014806d0df21bfc84386cf0da205ac4e7859506ee0fbc29f853702ae074435f805b004d011e0278b3313ce01f2014c043005100f60088f57001a1754038846f007a14fc0238f0123d21eec2778f5e808f003401e801113ce14fc7ab841908de01c46f181e51e5100f601e8ea7008e0674780404780223d5c237855916660584121403d80223d5c237845302be00447ab846f00e2234c72988930df2425c4118f5e802301c40088f59007a3d743df8ea701c23d6c0238e53011e043a023c04700223d6401e8f5d0332057e78085590ad22cca023c0111eb200f47ae87bf1d4e00342ea807108ee394c0cc8fe1053a0a8c7808f291e823d440f48047059a098c3a38f5503ae3c74101815e81c300f47ae842509863ec4861918a807b00447ac80710002138c239803d05e61ec43d68c7305b23d6c17b8ea71126394c46980a303523c04794855903d2038217bc4c905610bce0088f59007a0bbc23984e3001a175417b8e5301f20bcc28342f780223d6401e82ef014606a4794882f05e712c48c542ef80322aa216cc47321e2023c8d3403d807a042e0858f58807b1514281800d1bc217b2008c00d0022394c7f08fb90bd900460088fb91eb900460088ea7007a00342ea807101d648a2008c0710f7e3d7416c8e5301f211fc187801085b31efc0068fe10bd900463df8f5d00020ac400685d501f211fc00842c792ee3d7202ec00d0baa01c402e401189621324008850684cf3d8417a8f508473224c076889683bb19643288f511ec20bd4889419d824a006491d4197896212e446d8ea6831b394c038807e82d31efc75340e1a12e421c22c801702d101765a987030dce1d3400084b1097a065a006c00d00ba3d5c0708e5308fa16844ad88df00861614738813700e2006403f8a970df21c0484390cb031a2adc0ce81dc831b154c03891c902ee2bfc0c641dd92ca0cfc7a8862701ee0ca20cec3470702403a070c00d00ba16140cf8fe11e5216147388f571ebe47042ec902711be0304602843d189501b62ec859900510176036805d001a01f2036c51f001b04dc038853f01c23d7411c8f5900da3c040ce82671ca603e4006893702a206e454989bd04120aec2ca87bb0da2421c37f811d112647d475481dc8577155c7af400d81c2))) (q (ReplayFast.packedGroup 6 0x5a009c003001e0004009805d0fc5004e000800f19923a9c46084f7000e3ca400684b1002a1e54009401b82360764037401383d6000e0078003000e3ca400080530112068c78082bb001a3b8408c80111eb6004c7ae84e1012201c43e382a31ec23d4417a80ff1a4e07dc7af4003801a3b847ab804b00223d6c20d80131eba12cc2a0847908821e3484380071e5201c4001893303463c0443e8f5e80073d5c0088f5b00263d7423c800d096647dc56a800317a5004e0078fb90025005678c8ce90ef5004e00784f7000e3ca4008800d1dc201c47ab854100263c040fe81a31f9e1fe43af8ad516023a9c4728f5303b23c72009c00d1dc23d5c2a0800f000e3ca40088d8f1b220a747a080131d4e013446d91250fbe00648fb865705b60efc0e2862d1aa23d7c1de8dab0aae30f2009c00d1dc2046403380111eb6106c0258091002a004c00d401580223d6c20d84b9001a3b842a0804b002a110c08c807104ae05140098722802b1e4c009d0cb03b9003e01580131eb2001c79480111eb600347708071001e3d7400a8fcf1ca6272c01f80f900c500560038f2900263d642ea809f001e3d740088f5b1eb213a472989cb002d003e01580131eb2001c79480111eb600347708071008617542f08f5f001e00540d18e53021e11dc75391a70f7e1e747ab86d11a5500560038f2903fa00447ad800d1dc201c4000822d030605f48878ce7160204bc78e8ce10b3a04f2007c0430026363c6c88045002a001c79480430002004c0fe8045045a003400785e11dc2339c5858809043101160038f290056004c7ac81a302ee394c23b8b32808700ac0038f29002600447ad8f59083a0034770807100023f3c729803f021e11dc75391a7017e1efc3ce86cd1eae1b448d285410962165c83e82488057023c7ac4029815e3a9a00ac33d0029005e0038f2900223d6c0068ee100e200fc07c803d00f63d5c38186e70a0e12c425b875b1d4d00560068b73000e3ca40fe8ee1000208b40c1800f0cce218a009c01300223d6c7ac80150e4e2ff4453859b1ebe167478e80071e5207ec82e40159eb23c040068ee1023201c40158f5e802700347708f01023200447ad8f5909d201c425880151eae12e475388db1b5a004c7af40159e0200547ae8f59002e3a9c0218e531ebe07dc02280f1005101162ac800d1dc204640088f5b09d2024403880471a4d010e0088f5b00e2066a00bc045002b12c40088f5b000e3ca425b84b31d4e1d6c7ab40078002001c00a8ea7002e3d5c02184b117f1010e00380151d4e005c7ab8f5f1eba176c104804300ca01ac7298f590ebe17b4467911106d6030446640439ebe001c7ae85db01fa00447ad84eb03da02441548007002a3a9c00b8f570086015c3e38f6105ea0bec7a888691e9d015e0038f5d1eb211cc0088f5b083a43c40038f5d011e331a021c0071ebe3d742ed80fd00223d6c3d88fd2802f001c00a8ea71ebe3d742ed80111eb613ac0f6800d1dc201c420d84b3007a394c23c8019009610dc07e85070f621ecc3c886cf0882086c09f897b1525001e02380111eb6001c7ab8f5f09d607b4048800d1dc2005c729806d1e3a015c2cd8f530085015e0088f5b1ebe001c7ab809109d607b402380171ca6106c02b83850f962ff403a40578aa6155402b4075832e1232036c11b03aa167424887351021015e8fc8f58808f19643288266800f001c780800d1dc23d7c03a919721aa1d2402b807100da02f425785d500223d6c00080471d4e133c3cb851d066a13e4133406d9ebe001c7808075001a3b8408c80111eb613ac0f6809100e2349c3da80ef00d901d62a9855b00e9001e0038e5300f23c74100809501ea0034770803f00223d6c7af84eb03da0244038800122f20bb407484f91ec20bd432c8f5080f3394c0068ee100223d6c3b98f5e800f015c0088f5b1ebe13ac0068ee10bb201e4003826b1e39001e04a80071f723d62003cf5f0bb2015c0088f5b09d607b40488071000201ac14e82a31e823d4407d80070faa3d5417a840d1ec101e62a9855500eb23047ac406d9d4e3d4419a879680af003477081db02d1010e0068ee10a8208240088f5b00e23c040da81190ebe010c75340458f7e3d72021c4b90fdd00a61518f50802f019423e80f5216200a200ac00d1dc2076c00b40138056156c39787a11059004602280431d4e00540268f5f00263c740068ee100e2000405784c7099247dc7ae8f5708f2175c2a080570b2a154c2ab80111e0202d47e781d51e51015e2eb84e508f2013400080af09620034770811b00e21ef43dd872120ca421c3d887d310fa141c0ea8f0101fe3ca44418f50808b010c7538015009a3d7c0068ee100023d642aa80af0962131c2648f5d1eae070466691a4802b3d7c0218ea70902394c00a807501ee3d747a884c700da015c7ac84770aaa003477080710f7e009c7ab854103e6208a009cf5f0026010c7538481008a3d7403a800d1dc2236c2648f5723ee150423c89ba8027010c7538481008a3d7403a85d709ca003477088db096213247ab847900f2141c3d890d5002501e60228f5d00863a9c240807511b613247ab8479001a3b8402584b1224a175c27281bd00e202e405b80fd01fe3ca47a8807d05aa41247808f4f1e82155c11e81f90a52077a03ace5301f20052022c0431d4e12040008d8f1b22) (q (ReplayFast.packedGroup 6 0x92c36c884d0d3614b43428135053608fa04dc6a5049600a436c884d0d3614b4342813500570ce424d8e32805332ac34d8007049614b401f82310056443c05680c30daa026c8ce8127060200a4241829d01d9030e1258685015502b6010809b84961b548ce8bea805732ac05f8231000e00fc34d80190a5a472c04d80ad1da209a418080291e6600ac05ec139150902b6011824b00b60154706409b8d3600643528685013619fc8f680191956001c01f80bf04623b444d58a850272249a04dc6850a5a41148e58cab000e1a6c00c86a50496026c055c5b90e71026e05f8231007e092c1808f33046e00ac28c84610136211450580ea80a305540948366805300fc1188537005202fc799404b806e17dc15a80f2803f40e44c18d1717f234b417340139ae60d2a003cd6d0026007c064869f0a5a1a1400380511b8e05340e4842f13ce02ac00c8461053a08c41618285052e000439e88071e5e39247688f2b00960bc2055c29b0025014634f829b0d4a01440e940079ada01cc1d180ab0d560eb40d88057000e074a055cd6d0026007c064869f0a5a1a146e381c908c2004c064824b0a5a153c45786b303620eb419885c906f9004e6b6824b003e02ac064869f0a5a1a1419a82e305d61d7c05680130daa04d2056c6ad03a6153c1d6874f013a40ac06240138d3e14b43428dc7049e17e401284270a4e153c05786b3020e004a055c0ab0a5a36fa055c0bd019242f405580ef0b72388a055c1790185026e2fc814d00460eda00fc0ad003e0d3c064824b01c202ac0bb89550762472403e809b01e20a5418840ab81c20d241a8834f0192055431c80ab01df009c1d340e199e202b6056834f06a203840498039084614b46d940e186920e8c1a780c9049638341a4835101c219ec34f852d0d0a24e4482833508460b9c2b392bf07120a7428789b518110386125852d0b7200447068f0f1b2902b61a780c9049602b200fc0c9069e038400f80ab849614b4055826900b6383200fc025003e092c05683a519e218e404d40e18cf6092c34280e11a1203bc6b6823081df19ec12580e1109a03241d68d6d13a619b42658dee81c30d441a480e119d235b40aa40e18496038451a8d9508160c9a070c6dd0d660d3c018873f046103266b6801901920d4407080ef02a903c614c818481df038402a80ee81c30384078805919e103ce30c838d0b9d03c607080ef849609d2076c75f161a0222075c75f100d0386064867f1c3235b4064834f06a200e400c852d0946108c6d940c981921a9c6e385f50bee006434f824b0d0a33c4070817901d6363401c805904e903ae3538939171103863538fd51b8d032634f80190d4e371c2fb85f501920cd407040e388fe0202070c24b0a5a1a146ca81ef1b2a1a9c0b387571cd20552064c52d1d0d02fe10b8180817b00640ac854706dd02e60e38007057102de2a8804f00f502d6227805905d500b601691e281633f8408482690111025604a80b1016a31b43128fa1183902d648180b18af601e603c8b3a814302842d04095812a028e2c68d42812b0ea430f80948143163404a409f922e15fc5994095a18a2ce2048c6d703663a2a047ccb501d2183c183865a8103393c23e8f3e805b00cc0168e670a3d01f60498e6711b500fe00c83ba807b02044938f3d124600fc491808f0fd23e94040891d00fa24a4493862711e600f4054891f21a618ac7f640818102248a047c07d12520f9c4934081803201f4494892707ce1fac47f88e1018208d448d8917074601fe2c6804680fb01f4491869b0c3e34d4492407d9246249c79e80c10c3e091c492407b82c6154203cc61f167101d62c7858916ad01c66c4831a80df16cc24b406d87620c92028c051050501ae18a811680cf1b6c106406592d21612031c4f918fd01762c18b3080af0eb46f74047966e2de45bf80c1008e248489f857b1ada2d8a026c3451ccd011e59b859316fd011648380e312be011c022804d008d01160ff80451a3216bc69186730b4a474c2c883e301ce08b438c835e809b07fc022831507c5011e00c80451a3214dc36b85af1136185c45b86730c8a191c2d291d3176a3714231822702120eec4d585a106f20da430f8abb027225ca022c82b0dae011448382231b9208ac8be80e8808b16bc0728045232613d409940458dae03942d786a9026613f423486170cca100a021cd8704f500fe30f8924807b189448c40358d320d6a015c9f113c6121c4e4402982de25e200bc6db0bc2010432d4015938215f44ef4013820a383a008c2891cdd003e75283f6801b05f40978366800f07fc906400399f605fc098854c8003000c72980131eae11f400080131eae001c79480111eb600347708cf10a82003c25c8ea709622f942e4811e801f0004038800d002633c47708f570a8224cc00181b702e223e40088f5b1ebe13ac20d8e53007e11043c68715091a0cdc2cd8fa71e39000600780011ebd003e0098f57000611f47294001801a3b840018e53007e01c403f80111eb613ac000800f002a085401a80131eae106c0038f290df21c5424683370b360b2478e4001801e005410a802500263d5c0088f5b000212c425c8028802b004c7ab80031ca6003c0088f5b00e213dc7ae8f5f08f62d4c01e8b330df216f429d401380263d740088f5b001e1f1c7b084ed0006394c23f8f5f0bae) (ReplayFast.packedGroup 6 0x35240c38001002a007c19f86dd1fca274c0b281fd020200340d783750c9a10fa00fc1d3003e180401983fb0091012e34285848037180400d803280930cfc36e83f302b2182c8a4884d00560eca019c1d3067e1b7488086d30d720fcc0b383b3054e09f4073831313a63f8c414915b217e17f200fc33f0066007c88081c7087243d41b7827a80671a140ac401f87b20fec0ff81d3067e100c36e878b02b2196c89783ec8037074c201401580020cfc36e81871756344c15c8121002a0fcc1d982a71092048a00ac1d3030e120c1028015072e0e541cc82a708220aac0a6852d0bd2161200ac205239a05f400680330042359c1904001867e1b740c3829d0ebe3b9c0008015003e2eac66582b902421abc4c08049004e26ac025801b1445012e230899b2256013c8f690390d92196a024c6af009211844cd804f23da40e4364843e80931d7c02480bb00a613640e184251fb501263af8048803f061c3af833f0212037400f8ff900932264032401f853a061c3af8ee70212022401182bf01ba3f840008601067e009c4d5801b14022904532814f08763baa00dc0bd000900560c38001053a1d7c15b833f01ce035407280dd0112266c0f88021002a039c072875f056e0cfc0f886dd241a144c8338048802b039406a833f024207344c18027108a105c00a40018ebe0adc148829d067e007c0118021004a014c02780830bf2012c07380e503e2000432884fd0ebe014c024400181ca0cfc0008121045e144c45f400181ce03943af82b7067e07c47738001039a009c00d4001856e0cfc005827b01ce03943af81f106ee000436e83fb00aa0e546e3805b0f3e1fd4256855d0b0a3f04280405b99de36d43ba8d7880ab1a7c3a1865b1f6a15aa025c29d0ebe3b9c19f801f00460afc04182b70522012c02a805987aa2e7202ac121062e0e6a025c33f003e014c012875f053a1b74328839320d601264288027169d007e15b8fb30112034406a8109024208ec1ec8d72803721148484009800e002400d83d10136002400d813700aa00a400389e71d0a08c40a881ab217a007c0608b39009221442c68c22803f0d8414f8c41003e16fc5df89e316064254558401fa446170402c88028037006c02a824b066a460200dc009000e092c342801b003e151c025805b19b20e9a02dc24b19b214da025c009217e10a48608547000e092c342805b0a6e193c137401f8036002400389e70102007c025805b81b2016631289c9174e084c613404b8a5a152435690bd02a2001c12586850a6e009c0258939053a07bc0dc80df0abe184a024cfc3065a037a00fcb39018230144e082131741006e00480070036012459c8625003d012686089e7009213d428e810d0ea2201a024c0491e69006e02a8e9f0012001c799801b1e6a12dc00f8049809211cc79840499e6a012423c8f2e8093108c85f401b9e66015474f80090052001c125801b1e6212d43f18113223a04341758f2d1c92016c3cd8f2f097214d4060847d17b5006e79980551d3e0024003824b08a6006c196912a8037114c342801b0a8e3cbc40384b9003f2ce40608bda8037358c32b400999d20154014800719e234048f180091f4e006c2b4804900b1006e67891e31a0214b4003805519d200247d3854b0fba00a4125817d003e08cc0248f6500be006c1b281ba80bf180411980d5034e01f426284f90b5a0a6c7064049906608cc21184f7089a017c013912719ca3cec4f4401f99e2478c296800700aa33a4680800902fa3e9c3ee85c70a9600a400f81a70eca0124211844d197a025a024c24b0c0201f40248113230101f61f284d70956026200fccf11a0237e48f1852d000e0154674800902fa1f742e3801b1d0a381444092a3012e024c1f4401b99e2478c6808fa70052001c1258553108a007c2558f211e5a3dfc7bd8ee91d5e1764275801a801303948178df900b205d4887808103fa00fc4228ed11e6a3cdc74f8f1500123cca02ccfb70ad1015646d800700b20b1415882f901a201f402a87ab014a279c040849d0c01029685f81230846029202ac05900fa0be446d800700aa42fc049c42313850156003805902a201f416288db037205240e982f900aa024c125852d0d0a02ac2b082450c2600e2055c55f15e101f601480070562447417c82c511b602ac4f3860100fa0a6c013912701b23cec62040ab800e00fc0d0809ba17e108c2b4405991b6024c0148007015600fc678809b005a1f743df8059223a00e4211860101320a6c0139126815733a446d8007015624ec67840ab91b608c405580810c02127440381070fc502ae11888db0126478c3ee87bf00b22fe401c80d1084605f424180a5936a245a040c0bf018223a2014cd57005101f603e8479010100a600380290a6e1a9412586d9109a009c342852d0662029451685c90536344a052c69b0db204d204bc24b004a3af41d2407d81c6392a014c0290d361a94125852d0d0a01f401180ab048901f60038097014a024c34d80190d4a14b4342807d1cce02b46788a6d05f2184c57140ad8126399c03e869b00321a94342908300b21d6c0f78308812f1a6c00c86a50a5a1a1404b824f026a1acc2a490831d4102961258d8a8137150c67840298a5a1a6c01486d901361a1409a86a504961b6442680ad014a0cc474840ad8a5a0cc41729207215d026e014809b0d4a)))) (q (q (ReplayFast.packedGroup 6 0x6842f480b31951012e35886b70cca1a1433585e5009605842b28e70809701e402e804b177603fc65f405d99a61ac435b85e500f2196c33286850cd600347388ceb0f8e1582025c6b10d6e179402e8cd7015a1ecc367804a816b1a14059c2bd0aa639c2025c6850bae2d5c3438a7f195a330c02581a5034232cc65481ed027e124a056c5d709ca1a14286850b08fe11e4258921a815706ac66140a58c52014a050c00d0d0a019491c40919b9a133c6774079854601e201dc5530d0a234c01d40798542330c32c8dd700bb11fc006c00d00f100ce23182af0ecd003659e8563001a017459c8625165e14546aa8b3d0066245c36d8f4510b62cbc043c25f0dc9017650a8047167a01740038d4280bb0174023405b8b42016c0324077926a2812032c58700c9016e04380a107c200d446c83df00b6145445485b7008a051c7458c5d213a01da047c5b70dae18fc28a915b01220d0404740a1814200d469a8a3c8143021c00d8019014224e40e2805a8143021c1ef803511b20f8465e80e913d6146c02040878dae00d465380a4806b00d4050869d0d3615c40608b64806b00d4050856f0b4100d634d8081006a31bc3128c1f0b6e1b5c31f851500ce196c2d085a9069900d634e80a51716021c04080450d36145c0508689015626ac09f80350f86072a01acb1118de00d464140ab814a006455f40a78eda3792052c01b0a6d02865ae869d01822d6204dc02720da265a043c5f10be6327a040c69b1ce100a6043802907fe219c36c80810446052c30b40818102021e014840902220eaa014c019010e00a204ccb8504b22a12043c2250452020636c863f211e02040a9877a810336241c88d4d04e501c62da85ff1a09014664c80b48037006c038805110961b640608d4911be028467384170d760ed2038c01b0b4201bc1d680c1004501be00c8029800200f2011c95317fe33a429e401b805201f419f83b90db2352401183dd00360efc71983b51fc227fc1398cb505160c6432d909b1a06020200dc02907720cfc36c8d4900460f7403e801b0d760ed41398cb50cb6340c51e401b80520ee419f86d900de212c6a4802307ba01f435280711a8e18243fe86710cca1af432d8d03004e0a1400d8a3c80e30ee419f86d91096352401183dd00321a9431f86c90c8a32d432883b5044a021c08a86b9241e30ec91d807109aa0f242a285610e620c0a038c0190d4a0d4c6854051867e2c6c72b82290dfa1aec25086c908c900a62d0884b01820144014853c80a3030400c90f50b42105c29e402981aa0344069801902b21a141f990f500de1b6435280290766009c038884d1a06014405381c280df01bc04c863f1f7d026603786730cca19c466a8027008a18fc0e78d41040e0b4c31883ab075e1dec14d82b880df026c04c806f1096027e060802704aa2e3441d8b0e80df1b642d98fe91b3201ba04dc0991096030436c80191086026c2d98fe900df19ac332806f0b4e180c6e98e951a41026e42580c10032418204cca3d0b66026422880948133212c0608b29116a2ce404c8623170502662bd8a50812f3f9462e82b31dcd024e4008692811b30fc53f85bf14f9022e02f87eb0ede28cc54340839d223a0c8fd4081867205ec8eb407d87b6191c87440658b1a2d5a02fc05f0d461a3434783e718ea017c351868d07ce3274351868d07ce30342c3862718aa001c535405f80be1a8c346868911b2016c0a38cab199e16847d08c3112a5017e02f86a30d1a0d5a02fc05f00ca001c1f3807d0b1a28dc59c407d818e325a032c3e712b5017e02f806516ae161c2d0406587ce160c2c68aae80bf017c2c685a080bf001c351868d1922189c52d405b848e025200ac0151bd5015600a871a80a70054876404f875a0002019c033030e00641d1809e8093035481b845680770af4688402380461d546ff40238686107a00fc03f07fa1c7200dc6190c62185c86b4015911600543f58022802b006c43c8015003e222c06080c910d615ec42c401590ca006400a4023a10a21fa00dc01b10f1005641a8725011a022c00a401f90f2187c442401b8c4e209200ac1e1102d00363138b38800b006453f40039bf60622000c33f0002000c00685130a2a146c00286d31c6635f421a400d9a921b7432d82cb057217aa002c001000600bc30082ff030e0cfc36e86510a26145428d800d053a02ec044899b0042001418e8ad504a100160448023004e266c05981210c7609fc16e813b000a492a006c33f0002000c17f86510a26145400682a70526037a006c02f0d4e0a44245861904fe19a42fb803b024217f46dd84488007061c0008003001a1614008c36f0af1003619f82b9038e07fc11780cd04f61614003852d05fe36ca001c18700020cfc2c280030572071c1f68111075640e2001c187000218042c2833f0006012c36e8ac505fe00346a4854b094a006c1f98495002100360c3852d21ce037c2a28164800702e400180dd016d000e0868109075640e40904001801a061c0008015003e01240278003003e0cfc36e8f1910960dd2001c18704f6141406b800302c9013e02481870002005400f800d030e0e8c2828ad480932a8c2c980338b162cc2006c1870002005400f800d0d0a04ec688400d8c0235240c38001002a007c006822302ca074c080817d19d2400c29c812f0a3e1a0c2af80de801b) (q (ReplayFast.packedGroup 6 0x16c0098007001a004429e804300b60a240098007001a00442bd809504a622ec1a28e8e80a7016c144800d002616e400c9175233e154403d86730a660ec4182819f01bd010e02d8013000e003400880610a7900762618cfc8037006c025805b00a6117402180110039014e00c8013075a000419f804300b623dc4028f791a01006e0438013075a010c00d80a3224a0e842cd805b002216e4006809f1ada14bc2d484150f2e014a051c0430022287400983ad067e166c043801b00b6004404f8d6d0a5e3db41688eb6813f00445ff408b86e2016a043c00d010e164c01e40878dd6016a021c0130086395c023805b000e028a021c05b000e0064021405b80b6161c00640798cfa36ca032c0111501016e0088b58809f0b5c013404d80223e745c1401d9d562e0a008c6250182004430f801d009e001c0268b1d16862d341e68064809b016c02680110182091c4d840658aee011a026c04d00222d42026c04d0d4e0f9c3f5801d0022013c02d82810782009c53c825500f1016e02383ef00220074027800903c5013600889b0803b0304006805f0fd6004400c802704aa2e4c2c38caf2151004602780c1002200740038094803b00342c380110c3e2d6a00ac30b076201b41e74011809e030402f87eb002a004412a8fe7026e32bc21b834504ca007400686a7009a095426882e105ae127c44c805a809b01d4032401d8b7245d400e4011809e0cd41998011009a021c7f6404d8182013c008913f066a0ccc02640119f42030400a83551c8a16e4008405b80b6012c1aa805f0fd23e943f587b70ede011c045920b06b218ac330825b0b85023645f880504d900e6065803c802b00645298019009e005405485d104c10056060804f003220dc1a286a70156092c7c4801500722ca46df4039809e030400c88371a7a02ac1258f890d4e01d453f80c9068a02b4046809f0c560f14456869f007228d41c181790c7a0e7a056ca7f0b062d7a055c019001a15ec53d409f94ce3c1c315809e809f02ac060861f0c4e02cc2c080ab0182187c31380b3009e35b40568046809f02ac0608019009d02ce0178a20815b15dc50c40ab8156163400640ab808e00641e18be10b6e187c31380691441029626e91250ced028600980a5014208a41d8822102ee050c6df40a5a27e35b400940a1802635b402d409f8ba6012a04dc56f0019024614d800080773c64004401f8076007a03fc03b075d01de01d867880eb00ec14340698076336202ec03b1b81015601d8fa880a300ec32b402380761af200ac03b0cfa0cea009c0c100260054568401380260154060800d0b26008c48781371cd9004e0098d5b00fe0032009c07300260154060800d004e095414980510af6161c02e806915f6279c57a40699eea379202ec0730026009c15580c10036003402e8e3718e10146009800d0b1a104a009c055018200340288013004e09542c68b8d160d004e060805117fe014400680650772006c01d85b9077e1b74369826f109a260c00940518dbe0efc02a80c1003601cc0348b13068e1a445c6902304aa04dc2428051004d01a603486df077e01540608073013e3eac03a83e71cda1fac3b7813716e601da03ac0c115a101a61df83cd0182003419c8b1b12a501762c38c5280ab01cc0608a8080972dd402e804b00aa268c5b7805f00d21faa02ec01900ba2dbc060805f0fd601d40138255153601e63b787d71fce0d6409b865f037e2b5203acfa100b901a611a8b5480bb011c5ba804b16de160c3138b551436001c2bb8b6080ab006453e40539f0e397c2388f8a809f013c01e40519f562dca025c0c116dd005600a837701822c9a00ac03b002a016c02585b906ee14dc34880c10d461ce43f9871300a2145402380cf134d014600c83ab066a0f0a025c377004e095400c80c1171a2a0200ac01506ee03045c3401586ee14dc3028691078e012c3518a670ff646143f487f309e607b43bb871307ea0bd407d86370dde1b8c02a801500d20dfa025c3770096014455c8bb680a300641e3837701821a4453387fb230a18d4319820903da03ec372802704aa2e3454e88410149012e06083c70d2214dc35187fb0fd61fa43f9876f1f4a1c4c02590b30b7e27840fa809b00322642025c6910d461fcc38983c714ce18cc31a89e51b5e0fd4108820b119a1a4435187eb0ede00141678052807701d40068051009601e43428ddf1b6a0bd402e8dd70076373c2378dcd053a11246bc84b10c0e024201dc05d1bae47e402586650cd600ec2b2405d801a11cc23c8dcf00ba3732028c05100eb0a94025405d80961a1491640518ca2375c02e80511b9d01763e38dcd08f20032028c4730019012e33286850cd6012c00680510ac2269440a844880a3003403a805d00961a1427b80510a2a112423e91f90d621adc2f486650d0a1a1c33585530aca0af40d28d1520123f8a028c05d00a201d400686650d0a19ac23e85851ce202d42b281a11a29014603c86b90d0a108c5448c9900a2028405a8d0680eb012c02e80791b6a1a14006847d08ee37346e784490f2a12c428a80911af201d40ca405d8d6e199435886850cd6335c02e8cad0aca155c05682bd195239c405585e880bb017403c8cbf0d721a1434380ad0aa60af4654812502b634ec65282eb196e0b3447a800c815b1a142b9405d99861adc3588685034a) (ReplayFast.packedGroup 6 0x189c03d400d8016003c6fd80291c8e0034793402b8dba002c2028029109a02c4235402580de007600c8007007e005406d83e51b96071401282310039009603a8eb080070064001401d81123cb2001c0210046000c0038955098600742dc81c500a1007e00f80a080430014005802a803f363415a888905d213242e74003802a007c01189550b72339c00280070006187c0098edd111200940d680db07ca3994010818b1f2d000e00f801907723d240018028803f007c001802d800a00ae313802c8053022c016401f807a0064003803f005233a43e78155024a007a014c03f0462022479a402587ca036c7be401f9e12064c0c88e5d1fc23cd2003c019003e16e40038420803f35b41b74001813e007c01786a70001007e0058420800316dc01e80190002007c37240238842000c004400d88ea0032010c4770019003e018800e80030064000401d8d4a167a00ac09f1a6a1a7404c8013003a00541478420802b007404c80130c7e1b5400a8d350ce235042d68021101600dc1c384a70cb6073c0728d388043423c03e8e7b070d005600e8099002618fc00a8021211e01f473c8d351f6219cc8cf80808043007404c8013002a1b5400c86a51a6a2fa4040401d8132004c00a800b066a0eac0108d350ce619c4040801d233d008600a902f0a1e0f8c0e74015800a028436a863f002a002c00b915b0dca0cac6b74017812a010a00ac147012a011402580050032005402d80551a7a017c292806104b2021c64580a6802b00542da863f0daa145400b86710b5a2e6424c838b1d1607fc30b40179b12236404740159b1200d446c808f0841002e36e83390016005428a804122b500560058003067201c4224801523621b4c00b805d054a122200ac00b06721b7400a802101a208ac69283390dba196c18a80050c3e004c1d587da80430ce436e80150cb6000c2248071001601cc0028d870c3e004c165826d0582081472b82a5007a00e40ac85e71c55005600583bf1b0e0ce4289851b1d220c346be8e8906720efc005851b1d22144c00a800300e6395c152803d02b214aa00ac6d31afa38ca005c00b00061612005c005077e361c19c86dd1c2a16ac1da81ff0016196c13680a08017002c1dc86dd1c2a16ac0ff83bf076a000c6c3871f018a008c03584c51a0600ac2dd8e71082e063a005c6dd077e000c6c38e7102ee01b470a83b500b216ac0ff833900163e24288865b04ee01da005c6dd077e000c1dc8d871ce238541da8059067200ac00a808d237a1f8c03c400380e600341df8d8706721b7417e804b0006001c005889500ce0eb402b81b1000237741e283d70412021c01e884d076a00ac7419149006602347c58503010a115404980628017000c17e8073077e0ce436e85b5050201a41b68021213e1d7c1d681d280070bf403983bf06721b7400185b5050201a472b803d0002008481d800b07fe1b940414021813a2b9c83383f72285000e04b83bf0dba000c2d580211d7e0314011884d229a027c01489828043000c36e85ab043e08946c3826d013d000e04b8073001a0efc6c383390dba00f400083ff014a0c340488ee70ebe008432d809f00fe050431f86412072230c50f80af056200940014021812e01cc01e800101223b9c3af83ff077e1b743288107018a008c42687e1205e02bc010817d0a55024603980910079025e8d886d301460ee44e98096814b0a6c8eb40978da646c41dc8096814746c410f803d001a163c023400f806e003a050c61f0025027e00980998c3e001204ac625000b00145c2408b800a0262044c005017d021e0028b8a810b0014138407b800a083a038c00506c5019e002824080cb00145b44063800a31a2030c00515dd017e0028a4080b7001454f4055800a307a029c0051309013e0028a84809b00145134049800a29ba021c005169d00b60028a22804f00145ae401b800a283a009c005171d00462ba800c800b012400d805b000a009c00980110dca35d4733806d04a5006e02d8005004e004c02483b10b72006c050804d088a111c0218fe1034600b42a58673060a22a4193404380b6001401385b900920284021804d088e37a41e580130762003402782a70cb226d2027c005004e004c02480a104f20182026c05b000a009c2dc804d0b52004c1d880df00190136002802700b616e40219125010a0f2c029404980222ffc002802700b6010c00d80190092019c026902b1d19013602d8005004e00641fb801b0db601240338063008634c4746404980b6001401380130116145400685b900860124900846301490126026805b000a009c22385150db6010c00d8019224a022402483c300a9013602d8005004e004c045801907ee119c043800c800b0014009801900b60e8c02182ab08ce0a7414d800d136a037c28a8962800b004c12a800d0022269c02f87eb0fe61c4c026801100b6001409c858d12d635b486240058b1a0012026c76f0e4a006c008804300320d744c88a8b13fa25fc00283f91e8d010e02d80431802010c013805b0026017c3f5876f04ca097412a8019009a204c03885b5009e0dcc09b835d00c901c602d801b0022010c0048252809f1a9c021805b05021b6c02780710b9d010e02d8013000e010c03d40878a2a26d203dc00d002214f2021c05b00860974008887b1ccd018602d800d002215ec45d8e668087))) (q (ReplayFast.packedGroup 2 0x2412001c001005a0974198824b1b2a399c01140018046006401080050002187c00981c51e3204dc3538005002a001c03a80470c4e000c00d40018002008400280090496363401d8955003e3a92001c627009e0134024909500a5000600e80010032007400580030a06001429680250046423c01582a5001a) (q (ReplayFast.packedGroup 1 0x6001800100c9000e00b80050c3e004c3538c4d00ea00b4125802701360192000c02d00160074016824b0002000c004803b0e76255422281491272) (ReplayFast.packedGroup 0 0x2e00047d08011008d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40332 : (runProg 6 (evenMask 217) (s40332,get4 s40332 0) p40332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s40332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R Z5206 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,(R (R Z5688 u100 100) u115 115),Z1640,Z1640⟩,⟨Z2632,Z6636,Z2632,Z2632⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4405 u29 29) u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z998 84),(R (R (R Z5334 u29 29) u93 93) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z5824 u114 114),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4787 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5484,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u111 111),Z6104,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z543,(R Z4928 u78 78),Z543,Z543⟩,⟨(R Z1363 u28 28),(R (R Z5571 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2253 44),Z6376,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3610,(R Z7741 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4116 u78 78) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z791,(R (R Z5231 u29 29) u93 93),Z791,Z791⟩,⟨(R u1 Z1678 1),(R Z5730 u124 124),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6726,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z269,(R Z4485 u100 100),Z269,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5373,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1909,(R (R Z5862 u114 114) u124 124),Z1909,Z1909⟩,⟨(R (R Z3069 u115 115) u124 124),Z6937,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4819 u29 29) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5512 u29 29) u93 93),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z6172,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,(R Z7353 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z575,(R (R (R Z4970 u29 29) u78 78) u93 93),Z575,Z575⟩,⟨Z1391,(R (R Z5596 u100 100) u124 124),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z6448,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4289 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z5266 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5764,Z1734,Z1734⟩,⟨(R u120 Z2854 120),(R Z6761 u111 111),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4618,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1075 u93 93),Z5414,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u54 Z1943 54),Z5988,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3231,Z7038,Z3231,Z3231⟩⟩,⟨⟨Z461,Z4849,Z461,Z461⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5532 u29 29) u93 93),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u44 Z2151 44),Z6240,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z612,(R (R (R Z5000 u78 78) u100 100) u124 124),Z612,Z612⟩,⟨(R u126 Z1544 126),Z5631,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6512,Z2407,Z2407⟩,Z3729⟩⟩,⟨⟨⟨Z87,(R (R Z4380 u29 29) u93 93),Z87,Z87⟩,⟨Z895,Z5297,Z895,Z895⟩,⟨Z1791,Z5795,Z1791,Z1791⟩,⟨(R u57 Z2947 57),Z6848,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4737 u29 29) u78 78) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5447 u100 100),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R Z7097 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z493,Z4872,Z493,Z493⟩,⟨Z1319,(R (R Z5551 u29 29) u93 93),Z1319,Z1319⟩,⟨(R (R Z2236 u108 108) u111 111),Z6308,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5030 u78 78) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,(R Z5665 u100 100),Z1598,Z1598⟩,⟨Z2495,(R Z6568 u28 28),Z2495,Z2495⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3988,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5212,Z758,Z758⟩,⟨Z1649,(R (R Z5694 u100 100) u114 114),Z1649,Z1649⟩,⟨(R u54 Z2723 54),Z6656,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z4414 u29 29) u93 93) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1002 84),Z5342,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,(R Z5831 u115 115),Z1885,Z1885⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4793 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5490,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),Z6116,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R (R Z4938 u29 29) u78 78) u93 93),Z547,Z547⟩,⟨Z1370,(R (R (R Z5577 u29 29) u93 93) u115 115),Z1370,Z1370⟩,⟨(R u44 Z2257 44),Z6400,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3619,(R Z7749 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4212,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z803,(R Z5247 u100 100),Z803,Z803⟩,⟨(R u65 Z1695 65),Z5737,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6738 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z289,(R Z4532 u114 114),Z289,Z289⟩,⟨Z1023,(R Z5380 u124 124),Z1023,Z1023⟩,⟨Z1920,Z5958,Z1920,Z1920⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6964,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4825 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5517 u29 29) u93 93),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2100 57),Z6188,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z583,(R (R (R Z4975 u29 29) u78 78) u93 93),Z583,Z583⟩,⟨(R u84 Z1422 84),Z5608,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u111 111),Z6464,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4315 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5273,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5770,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2865,(R Z6783 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z316 7),Z4645,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u54 Z1080 54),(R (R Z5421 u29 29) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨Z3255,(R Z7058 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z470,(R Z4857 u124 124),Z470,Z470⟩,⟨(R u121 Z1265 121),(R (R (R Z5536 u29 29) u93 93) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),(R Z6254 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3471,(R Z7526 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5010 u78 78) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1562,(R (R Z5641 u114 114) u124 124),Z1562,Z1562⟩,⟨Z2417,Z6532,Z2417,Z2417⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4386 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R (R Z5305 u115 115) u124 124),Z907,Z907⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5800 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u121 Z2951 121),Z6857,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4745 u78 78) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1127 u118 118),Z5454,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),Z6052,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R Z7128 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z515,Z4882,Z515,Z515⟩,⟨Z1328,(R (R (R Z5557 u29 29) u93 93) u124 124),Z1328,Z1328⟩,⟨(R (R Z2240 u108 108) u111 111),Z6324,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3548,Z7652,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5040 u78 78) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u93 93),(R Z5673 u100 100),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6584,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4014,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z772,Z5221,Z772,Z772⟩,⟨Z1656,(R Z5704 u100 100),Z1656,Z1656⟩,⟨Z2757,Z6688,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4420 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5354 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1895,(R (R Z5838 u114 114) u115 115),Z1895,Z1895⟩,⟨(R u57 Z3022 57),(R Z6898 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4809,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R (R Z5497 u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2059 120),(R Z6130 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3382,Z7267,Z3382,Z3382⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4946 u78 78) u114 114),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1376,(R (R Z5583 u29 29) u93 93),Z1376,Z1376⟩,⟨(R u44 Z2261 44),(R Z6412 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3635,Z7769,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z807 u78 78),(R (R Z5253 u100 100) u115 115),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5743 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2840,(R Z6745 u111 111),Z2840,Z2840⟩⟩,⟨⟨Z296,(R Z4582 u124 124),Z296,Z296⟩,⟨(R Z1049 u29 29),(R Z5395 u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R u126 Z3200 126),(R Z6993 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4838 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2117 121),Z6204,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,(R Z7446 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z593,(R Z4983 u78 78),Z593,Z593⟩,⟨(R u84 Z1428 84),(R Z5612 u115 115),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),(R Z6484 u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),(R Z5279 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5777 u114 114) u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6798,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4666 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1092 54),(R (R (R Z5425 u29 29) u93 93) u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨(R Z3261 u111 111),(R Z7072 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z482,Z4861,Z482,Z482⟩,⟨(R u121 Z1277 121),(R (R Z5541 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6268,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3501,(R Z7578 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5015 u78 78) u114 114),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1578,(R Z5655 u100 100),Z1578,Z1578⟩,⟨Z2426,(R Z6544 u28 28),Z2426,Z2426⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4392 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5313 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z5806 u114 114),Z1822,Z1822⟩,⟨(R u121 Z2955 121),(R Z6866 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4769,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5464,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z6064 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,Z7137,Z3326,Z3326⟩⟩,⟨⟨Z523,(R Z4890 u114 114),Z523,Z523⟩,⟨Z1338,(R (R (R Z5561 u29 29) u93 93) u115 115),Z1338,Z1338⟩,⟨(R u44 Z2245 44),Z6348,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5052 u78 78) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R Z5678 u100 100) u124 124),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4068 u29 29) u78 78) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,(R (R Z5226 u29 29) u93 93),Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z5715 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2767 u118 118),Z6716,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4455,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),Z5363,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1900,(R Z5848 u124 124),Z1900,Z1900⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4815 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5505,Z1182,Z1182⟩,⟨(R u120 Z2072 120),Z6148,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z561 44),(R Z4965 u78 78),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1386,(R Z5589 u100 100),Z1386,Z1386⟩,⟨(R u44 Z2267 44),Z6424,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3644,(R Z7788 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4268 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,Z5258,Z811,Z811⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,⟨(R Z2849 u56 56),Z6756,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z303 7),Z4596,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1070 u93 93),(R Z5404 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,Z5976,Z1931,Z1931⟩,⟨(R u126 Z3206 126),Z7001,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z452,(R (R Z4843 u100 100) u114 114),Z452,Z452⟩,⟨(R u120 Z1223 120),(R (R (R (R Z5526 u29 29) u93 93) u100 100) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2125 121),Z6216,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3449,Z7453,Z3449,Z3449⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4991 u78 78) u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5623 u124 124),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2391 126),Z6500,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,(R Z5292 u114 114),Z882,Z882⟩,⟨Z1787,(R Z5788 u124 124),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4706 u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨(R Z1974 u118 118),(R Z6020 u111 111),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3294 126),Z7077,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4867,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5545 u29 29) u93 93) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z6292,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z657,(R Z5021 u78 78),Z657,Z657⟩,⟨Z1586,(R Z5659 u100 100),Z1586,Z1586⟩,⟨(R u44 Z2461 44),(R Z6552 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3786⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4399 u29 29) u93 93) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z5329 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u44 Z1829 44),(R Z5816 u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2959 121),Z6885,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4774,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5472,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6080,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3351,(R Z7155 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z535,(R Z4899 u124 124),Z535,Z535⟩,⟨Z1355,(R (R (R Z5566 u29 29) u93 93) u114 114),Z1355,Z1355⟩,⟨(R u44 Z2249 44),(R Z6362 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3574,(R Z7734 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z725 7),Z5198,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5683 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6612,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5207,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R Z5689 u100 100),Z1642,Z1642⟩,⟨(R Z2634 u52 52),(R Z6642 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4406 u29 29) u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),(R (R Z5336 u29 29) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1873,(R (R Z5826 u114 114) u124 124),Z1873,Z1873⟩,⟨(R u121 Z2964 121),Z6890,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4789,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5486 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨Z544,(R (R Z4931 u78 78) u114 114),Z544,Z544⟩,⟨(R Z1364 u28 28),(R (R (R Z5573 u29 29) u93 93) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2254 44),Z6380,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3613,(R Z7742 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4197 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R (R (R Z5233 u29 29) u93 93) u124 124),Z794,Z794⟩,⟨(R u65 Z1689 65),(R Z5732 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6731,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z270,(R Z4486 u100 100),Z270,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5374,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1911,(R (R Z5868 u115 115) u124 124),Z1911,Z1911⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6939,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4820 u29 29) u93 93) u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5513 u29 29) u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3418,Z7362,Z3418,Z3418⟩⟩,⟨⟨Z577,(R (R (R Z4971 u29 29) u78 78) u93 93),Z577,Z577⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨Z2330,Z6452,Z2330,Z2330⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4292 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5268,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1737,(R Z5766 u124 124),Z1737,Z1737⟩,⟨(R u120 Z2855 120),Z6764,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4631 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R (R Z5418 u29 29) u93 93),Z1076,Z1076⟩,⟨Z1951,(R Z5990 u28 28),Z1951,Z1951⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7043 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z462,Z4850,Z462,Z462⟩,⟨(R u120 Z1228 120),(R (R Z5533 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6244,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨(R Z620 u29 29),(R Z5002 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5632 u114 114),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2409,Z6514,Z2409,Z2409⟩,Z3732⟩⟩,⟨⟨⟨Z88,(R (R Z4382 u29 29) u93 93),Z88,Z88⟩,⟨(R u84 Z901 84),(R Z5299 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1813 u100 100),(R Z5796 u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4739 u78 78) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R (R Z5448 u100 100) u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z6040,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,Z7100,Z3318,Z3318⟩⟩,⟨⟨Z499,(R Z4874 u124 124),Z499,Z499⟩,⟨Z1320,(R (R Z5552 u29 29) u93 93),Z1320,Z1320⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6312 u28 28),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3545,Z7597,Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5034 u78 78) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R Z5668 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2500,Z6572,Z2500,Z2500⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3996 u29 29) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z761,Z5214,Z761,Z761⟩,⟨Z1652,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1652,Z1652⟩,⟨(R u54 Z2729 54),(R Z6664 u111 111),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4415 u29 29) u93 93) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5346 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1888,(R Z5833 u124 124),Z1888,Z1888⟩,⟨(R u57 Z3019 57),Z6894,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4797 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5492 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),Z6120,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3376,(R (R Z7254 u28 28) u111 111),Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R Z4940 u78 78) u100 100),Z548,Z548⟩,⟨Z1372,(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),Z1372,Z1372⟩,⟨(R u44 Z2258 44),Z6404,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3620,(R (R Z7751 u28 28) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4232 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,(R Z5248 u100 100),Z804,Z804⟩,⟨(R u65 Z1698 65),(R Z5739 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z6740,Z2825,Z2825⟩⟩,⟨⟨Z292,Z4540,Z292,Z292⟩,⟨(R Z1044 u29 29),Z5381,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1921,Z5960,Z1921,Z1921⟩,⟨(R u126 Z3195 126),Z6965,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4832 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z5519 u29 29) u93 93) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),Z6192,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3427,(R Z7434 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z584,(R (R (R (R Z4977 u29 29) u78 78) u93 93) u124 124),Z584,Z584⟩,⟨Z1423,Z5609,Z1423,Z1423⟩,⟨Z2346,Z6468,Z2346,Z2346⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4316 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R Z5275 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),(R Z5772 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2866,Z6785,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z317 7),Z4648,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5422 u29 29) u93 93),Z1082,Z1082⟩,⟨Z1959,Z6000,Z1959,Z1959⟩,⟨(R Z3258 u111 111),Z7059,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z476,Z4858,Z476,Z476⟩,⟨(R u121 Z1270 121),(R (R (R Z5537 u29 29) u93 93) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),(R Z6256 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3472,Z7531,Z3472,Z3472⟩⟩,⟨⟨Z638,(R Z5012 u78 78),Z638,Z638⟩,⟨Z1563,Z5649,Z1563,Z1563⟩,⟨Z2418,(R Z6536 u28 28),Z2418,Z2418⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4387 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u114 114),(R Z5306 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1817 u115 115),Z5801,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2952 121),Z6858,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4747 u78 78),Z334,Z334⟩,⟨(R Z1128 u118 118),(R Z5458 u114 114),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),Z6056,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R Z7129 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z518,(R Z4883 u114 114),Z518,Z518⟩,⟨Z1331,(R (R Z5558 u29 29) u93 93),Z1331,Z1331⟩,⟨(R Z2241 u111 111),Z6328,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3550,(R Z7690 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z5041 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,(R (R Z5674 u100 100) u114 114),Z1604,Z1604⟩,⟨(R Z2504 u111 111),(R Z6592 u111 111),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4022,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z774,(R (R Z5222 u29 29) u93 93),Z774,Z774⟩,⟨Z1657,(R (R Z5707 u100 100) u124 124),Z1657,Z1657⟩,⟨Z2758,(R Z6708 u111 111),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4434,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5356 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,(R Z5839 u114 114),Z1897,Z1897⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4812,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5498 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),Z6136,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4950 u78 78) u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1377,(R (R (R Z5586 u29 29) u93 93) u124 124),Z1377,Z1377⟩,⟨(R u44 Z2262 44),Z6416,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3639,Z7771,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z808 u78 78),(R Z5254 u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5748 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6748,Z2842,Z2842⟩⟩,⟨⟨(R Z297 u78 78),Z4590,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1053,Z5396,Z1053,Z1053⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u126 Z3202 126),(R Z6995 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4839 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R (R Z5523 u29 29) u93 93) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2119 121),Z6206,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7447 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4985 u78 78) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1431 84),Z5613,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2382 126),Z6492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4371 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R Z5280 u115 115),Z859,Z859⟩,⟨Z1765,(R Z5778 u114 114),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6808 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5427 u29 29) u93 93),Z1103,Z1103⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R Z3263 u111 111),Z7073,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z486,(R Z4862 u114 114),Z486,Z486⟩,⟨(R Z1282 u93 93),(R (R Z5542 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z3503,Z7581,Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R Z5017 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1579 u29 29),(R Z5656 u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2427,(R Z6546 u28 28),Z2427,Z2427⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4393 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),Z5326,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1823 44),(R Z5807 u115 115),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4770 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z5466,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,Z7146,Z3328,Z3328⟩⟩,⟨⟨Z525,(R (R Z4892 u114 114) u124 124),Z525,Z525⟩,⟨Z1339,(R (R Z5562 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u44 Z2246 44),Z6352,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3569,Z7705,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z5193,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5679 u100 100),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z6606,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4076 u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R (R Z5227 u29 29) u93 93),Z780,Z780⟩,⟨(R u1 Z1666 1),Z5716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2769 u118 118),Z6723,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z247,Z4467,Z247,Z247⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5365,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1902,(R Z5852 u124 124),Z1902,Z1902⟩,⟨(R u121 Z3056 121),Z6925,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4816 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R (R (R Z5509 u29 29) u93 93) u100 100),Z1184,Z1184⟩,⟨(R u120 Z2076 120),Z6152,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩,⟨⟨(R u44 Z564 44),(R (R (R Z4966 u29 29) u78 78) u93 93),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1388,(R Z5591 u100 100),Z1388,Z1388⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨Z3645,Z7798,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z4276,Z35,Z35⟩,⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z5755 u114 114),Z1724,Z1724⟩,⟨(R Z2850 u56 56),Z6757,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4600 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R (R Z5406 u114 114) u124 124),Z1072,Z1072⟩,⟨(R u54 Z1934 54),Z5980,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3209 126),Z7016,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z453,(R Z4845 u100 100),Z453,Z453⟩,⟨(R u120 Z1224 120),(R (R (R Z5528 u29 29) u93 93) u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z6224 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3451,Z7456,Z3451,Z3451⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4992 u78 78) u100 100),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1443 u124 124),Z5625,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2396 u78 78),Z6504,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z884,(R Z5293 u115 115),Z884,Z884⟩,⟨Z1788,(R Z5790 u114 114),Z1788,Z1788⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6841 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4707 u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1110,Z5434,Z1110,Z1110⟩,⟨(R Z1975 u118 118),Z6028,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7083,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z490,Z4868,Z490,Z490⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5547 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6296,Z2207,Z2207⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z663,(R Z5022 u78 78),Z663,Z663⟩,⟨Z1588,(R (R Z5661 u100 100) u124 124),Z1588,Z1588⟩,⟨Z2463,(R (R Z6558 u28 28) u111 111),Z2463,Z2463⟩,Z3821⟩⟩,⟨⟨⟨Z163,(R (R (R Z4400 u29 29) u93 93) u114 114),Z163,Z163⟩,⟨(R u84 Z948 84),(R (R Z5331 u29 29) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1831,(R Z5817 u114 114),Z1831,Z1831⟩,⟨(R u121 Z2960 121),Z6886,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4778 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5475 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨Z538,Z4900,Z538,Z538⟩,⟨Z1358,(R (R (R Z5567 u29 29) u93 93) u115 115),Z1358,Z1358⟩,⟨(R u44 Z2250 44),(R Z6364 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3575,(R Z7735 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z733 71),Z5201,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R (R Z5685 u100 100) u124 124),Z1635,Z1635⟩,⟨(R u54 Z2567 54),(R Z6620 u111 111),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3927 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R Z5208 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,(R (R Z5691 u100 100) u124 124),Z1644,Z1644⟩,⟨Z2719,(R Z6644 u111 111),Z2719,Z2719⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4407 u29 29) u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5338 u29 29) u93 93) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1876,(R Z5827 u114 114),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4791,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5487,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6112,Z2035,Z2035⟩,⟨Z3372,(R Z7248 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z545,(R (R Z4935 u78 78) u124 124),Z545,Z545⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2255 44),Z6384,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3615,(R Z7743 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4199 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,(R (R Z5234 u29 29) u93 93),Z801,Z801⟩,⟨(R u65 Z1692 65),Z5734,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6732,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z285,(R Z4487 u100 100),Z285,Z285⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5375,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1914,Z5954,Z1914,Z1914⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6941,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4822 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u56 56),(R (R Z5514 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2095 57),Z6180,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,Z7370,Z3422,Z3422⟩⟩,⟨⟨Z578,(R (R (R Z4972 u29 29) u78 78) u93 93),Z578,Z578⟩,⟨Z1393,(R Z5602 u114 114),Z1393,Z1393⟩,⟨(R Z2342 u111 111),(R Z6456 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,Z5767,Z1743,Z1743⟩,⟨(R u120 Z2859 120),Z6772,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z313 7),Z4633,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1077,(R (R (R Z5419 u29 29) u93 93) u100 100),Z1077,Z1077⟩,⟨Z1952,(R Z5992 u28 28),Z1952,Z1952⟩,⟨(R (R Z3233 u61 61) u64 64),Z7045,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z464,(R Z4853 u114 114),Z464,Z464⟩,⟨Z1235,(R (R Z5534 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2171,Z6248,Z2171,Z2171⟩,⟨Z3469,Z7505,Z3469,Z3469⟩⟩,⟨⟨Z621,(R (R Z5006 u78 78) u114 114),Z621,Z621⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨Z2413,Z6516,Z2413,Z2413⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4383 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5301 u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5797 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u121 Z2949 121),Z6851,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4741 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z5450 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z6044,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,Z7107,Z3319,Z3319⟩⟩,⟨⟨Z503,Z4876,Z503,Z503⟩,⟨Z1322,(R (R (R Z5553 u29 29) u93 93) u114 114),Z1322,Z1322⟩,⟨(R (R Z2238 u108 108) u111 111),Z6316,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3546,Z7605,Z3546,Z3546⟩⟩,⟨⟨Z705,(R (R Z5036 u78 78) u114 114),Z705,Z705⟩,⟨(R Z1601 u93 93),(R (R Z5670 u100 100) u124 124),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2501 u108 108) u111 111),Z6576,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4002 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z770,Z5215,Z770,Z770⟩,⟨Z1653,(R (R Z5701 u100 100) u115 115),Z1653,Z1653⟩,⟨Z2735,Z6672,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4416 u29 29) u93 93) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5352 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5834,Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4799 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z5493,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),Z6124,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3378,Z7258,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z550 44),(R Z4942 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1373,(R (R (R Z5580 u29 29) u93 93) u115 115),Z1373,Z1373⟩,⟨(R u44 Z2259 44),Z6408,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3632,(R Z7754 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4236 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z805 u78 78),(R Z5251 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1700 65),(R (R Z5741 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,Z6741,Z2836,Z2836⟩⟩,⟨⟨(R Z294 u78 78),Z4554,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1046,Z5383,Z1046,Z1046⟩,⟨Z1922,Z5962,Z1922,Z1922⟩,⟨(R u126 Z3198 126),Z6985,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4834,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5520 u29 29) u93 93),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2112 121),(R Z6196 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,(R Z7444 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z586,(R (R (R Z4978 u29 29) u78 78) u93 93),Z586,Z586⟩,⟨(R u84 Z1425 84),Z5610,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u111 111),Z6472,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z5276,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5773,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2877 u115 115),Z6786,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4649 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5423 u29 29) u93 93),Z1088,Z1088⟩,⟨Z1961,Z6002,Z1961,Z1961⟩,⟨Z3259,Z7061,Z3259,Z3259⟩⟩,⟨⟨Z480,Z4859,Z480,Z480⟩,⟨(R u121 Z1271 121),(R (R Z5538 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),Z6260,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3498,Z7532,Z3498,Z3498⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5013 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1574 u29 29),(R Z5653 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2423,(R Z6538 u28 28),Z2423,Z2423⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4388 u29 29) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5308 u124 124),Z917,Z917⟩,⟨Z1819,(R Z5803 u114 114),Z1819,Z1819⟩,⟨(R u121 Z2953 121),(R Z6860 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4749 u78 78) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5460,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6060,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,(R Z7130 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z519,Z4885,Z519,Z519⟩,⟨Z1336,(R (R Z5559 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u44 Z2243 44),Z6332,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3563,(R (R Z7694 u28 28) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u93 93),(R (R Z5675 u100 100) u115 115),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6600,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4060 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z775,(R (R (R Z5223 u29 29) u93 93) u100 100),Z775,Z775⟩,⟨Z1658,(R Z5711 u114 114),Z1658,Z1658⟩,⟨Z2761,Z6713,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4437,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,(R (R Z5841 u114 114) u124 124),Z1898,Z1898⟩,⟨(R u57 Z3031 57),Z6910,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R (R Z4813 u29 29) u93 93),Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z5499 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2070 120),Z6138,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z557,(R (R (R Z4952 u29 29) u78 78) u93 93),Z557,Z557⟩,⟨Z1379,(R Z5587 u100 100),Z1379,Z1379⟩,⟨(R u44 Z2264 44),Z6420,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3641,Z7775,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4259 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R (R Z5256 u100 100) u124 124),Z809,Z809⟩,⟨Z1706,Z5749,Z1706,Z1706⟩,⟨Z2843,Z6749,Z2843,Z2843⟩⟩,⟨⟨(R Z298 u78 78),Z4594,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1056,(R Z5397 u114 114),Z1056,Z1056⟩,⟨(R u54 Z1927 54),Z5972,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 Z3203 126),(R Z6996 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z436,(R Z4840 u100 100),Z436,Z436⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R (R Z5524 u29 29) u93 93) u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2121 121),Z6208,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3445,(R Z7448 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z595 u108 108),(R Z4987 u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1432,(R Z5615 u124 124),Z1432,Z1432⟩,⟨(R u126 Z2386 126),(R Z6494 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4372 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5281,Z864,Z864⟩,⟨Z1773,(R Z5782 u115 115),Z1773,Z1773⟩,⟨(R u120 Z2914 120),Z6811,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4688 u114 114) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R (R Z5429 u29 29) u93 93) u124 124),Z1105,Z1105⟩,⟨(R Z1971 u118 118),Z6012,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7074,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4864,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1288,(R (R Z5543 u29 29) u93 93),Z1288,Z1288⟩,⟨(R u44 Z2194 44),Z6276,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3505,(R Z7588 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R Z5019 u78 78) u124 124),Z653,Z653⟩,⟨Z1584,(R (R Z5657 u100 100) u114 114),Z1584,Z1584⟩,⟨Z2454,(R Z6548 u28 28),Z2454,Z2454⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4395 u29 29) u93 93),Z141,Z141⟩,⟨(R Z942 u20 20),(R (R Z5327 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5810 u115 115),Z1825,Z1825⟩,⟨(R u121 Z2957 121),(R Z6875 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4772 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5467 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6072,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3333,Z7147,Z3333,Z3333⟩⟩,⟨⟨Z526,(R Z4893 u114 114),Z526,Z526⟩,⟨Z1340,(R (R (R Z5564 u29 29) u93 93) u124 124),Z1340,Z1340⟩,⟨(R u44 Z2247 44),Z6356,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5194 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5680 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6608,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4084 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,(R (R (R Z5229 u29 29) u93 93) u114 114),Z783,Z783⟩,⟨(R u1 Z1672 1),Z5721,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u118 118),Z6724,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z267,(R Z4476 u100 100),Z267,Z267⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5367 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1903,(R (R Z5856 u114 114) u115 115),Z1903,Z1903⟩,⟨(R u121 Z3057 121),Z6927,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4817 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R (R Z5510 u29 29) u93 93),Z1196,Z1196⟩,⟨(R Z2078 u100 100),(R Z6160 u111 111),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z573,(R (R (R (R Z4967 u29 29) u78 78) u93 93) u100 100),Z573,Z573⟩,⟨Z1389,(R (R Z5592 u100 100) u114 114),Z1389,Z1389⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,⟨Z3647,(R Z7800 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z5262 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,Z5757,Z1726,Z1726⟩,⟨Z2851,Z6758,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z305 7),(R Z4602 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u93 93),(R Z5407 u114 114),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1937,Z5984,Z1937,Z1937⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7017,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z456,(R (R Z4847 u100 100) u124 124),Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R (R (R Z5530 u29 29) u93 93) u100 100) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,(R Z7458 u111 111),Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z4995 u78 78) u100 100),Z599,Z599⟩,⟨(R u126 Z1539 126),Z5628,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6506,Z2402,Z2402⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4377 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z5294,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,⟨(R u57 Z2941 57),(R Z6843 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4734 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R Z5443 u100 100),Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z6030,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7084,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4869,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5549 u29 29) u93 93) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2230,Z6300,Z2230,Z2230⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5023 u78 78) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1589,(R Z5662 u100 100),Z1589,Z1589⟩,⟨(R u44 Z2472 44),(R (R Z6560 u28 28) u111 111),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4402 u29 29) u93 93) u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z969 u115 115),(R (R Z5332 u29 29) u93 93),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u44 Z1833 44),(R Z5818 u115 115),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4782 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5476 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z6092 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z540,(R Z4921 u78 78),Z540,Z540⟩,⟨Z1361,(R (R Z5568 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u44 Z2251 44),Z6368,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3608,(R Z7736 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z736 71),(R Z5202 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,(R Z5686 u100 100),Z1637,Z1637⟩,⟨(R u54 Z2579 54),Z6628,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z754 u111 111),(R Z5210 u100 100),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1646,(R Z5692 u100 100),Z1646,Z1646⟩,⟨(R u54 Z2722 54),Z6652,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4408 u29 29) u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R (R Z5339 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,(R Z5828 u115 115),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6892,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4792,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5488 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6114,Z2052,Z2052⟩,⟨Z3373,(R Z7250 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z546,(R Z4937 u78 78),Z546,Z546⟩,⟨Z1369,(R (R (R Z5576 u29 29) u93 93) u114 114),Z1369,Z1369⟩,⟨(R u44 Z2256 44),(R Z6392 u111 111),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3616,(R (R Z7745 u28 28) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4200 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z802,(R Z5245 u124 124),Z802,Z802⟩,⟨(R u65 Z1694 65),(R Z5736 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6733,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z286,(R (R Z4506 u100 100) u124 124),Z286,Z286⟩,⟨(R u84 Z1017 84),(R Z5376 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z5956,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4824 u29 29) u93 93) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5515 u29 29) u93 93) u114 114),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2097 57),Z6184,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,Z7404,Z3424,Z3424⟩⟩,⟨⟨Z580,(R (R (R (R Z4973 u29 29) u78 78) u93 93) u114 114),Z580,Z580⟩,⟨Z1421,(R Z5606 u124 124),Z1421,Z1421⟩,⟨(R Z2344 u111 111),Z6460,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4313 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5271 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5768 u114 114),Z1756,Z1756⟩,⟨(R u120 Z2860 120),Z6779,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4636,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R (R Z5420 u29 29) u93 93),Z1079,Z1079⟩,⟨Z1954,Z5996,Z1954,Z1954⟩,⟨(R (R Z3234 u61 61) u64 64),Z7046,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z469,Z4855,Z469,Z469⟩,⟨(R u57 Z1239 57),(R (R Z5535 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,⟨Z3470,Z7515,Z3470,Z3470⟩⟩,⟨⟨(R Z623 u29 29),(R Z5008 u78 78),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1560,(R Z5636 u124 124),Z1560,Z1560⟩,⟨Z2415,(R Z6524 u111 111),Z2415,Z2415⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4384 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5302 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5798,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z2950 121),Z6856,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4743 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R (R Z5452 u100 100) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),Z6048,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,Z7121,Z3320,Z3320⟩⟩,⟨⟨Z514,(R Z4881 u124 124),Z514,Z514⟩,⟨Z1326,(R (R Z5555 u29 29) u93 93),Z1326,Z1326⟩,⟨(R Z2239 u108 108),Z6320,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R Z5038 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1602 u93 93),(R Z5671 u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2502 u108 108) u111 111),Z6580,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4012,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z771,(R Z5220 u124 124),Z771,Z771⟩,⟨Z1654,(R (R Z5703 u100 100) u124 124),Z1654,Z1654⟩,⟨Z2738,(R Z6680 u111 111),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4418 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5353 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1894,(R Z5837 u124 124),Z1894,Z1894⟩,⟨(R u57 Z3021 57),Z6896,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4807 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5495 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z6128,Z2058,Z2058⟩,⟨Z3380,Z7265,Z3380,Z3380⟩⟩,⟨⟨Z551,(R Z4944 u78 78),Z551,Z551⟩,⟨Z1375,(R (R (R Z5582 u29 29) u93 93) u124 124),Z1375,Z1375⟩,⟨(R u44 Z2260 44),(R Z6410 u28 28),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3633,(R (R Z7760 u28 28) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z806 u78 78),(R (R Z5252 u100 100) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1701 65),(R Z5742 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2839,Z6743,Z2839,Z2839⟩⟩,⟨⟨(R Z295 u78 78),Z4562,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1047 u29 29),(R Z5384 u114 114),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1923,Z5964,Z1923,Z1923⟩,⟨(R u126 Z3199 126),(R Z6992 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4836 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1217 120),(R (R (R Z5521 u29 29) u93 93) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),Z6200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3430,(R Z7445 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z589,(R Z4981 u78 78),Z589,Z589⟩,⟨Z1426,(R Z5611 u114 114),Z1426,Z1426⟩,⟨(R u126 Z2377 126),Z6476,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z5278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5775 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6788,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4665 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1089 54),(R (R Z5424 u29 29) u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨(R Z3260 u111 111),Z7063,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z481,Z4860,Z481,Z481⟩,⟨(R u121 Z1276 121),(R (R (R Z5540 u29 29) u93 93) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6264,Z2187,Z2187⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5014 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1577 u29 29),(R Z5654 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2425,(R Z6542 u28 28),Z2425,Z2425⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4390 u29 29) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5312 u124 124),Z935,Z935⟩,⟨(R u44 Z1820 44),(R (R Z5805 u114 114) u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2954 121),Z6864,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4768,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5462 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6062 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7132 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z4887 u124 124),Z522,Z522⟩,⟨Z1337,(R (R (R Z5560 u29 29) u93 93) u114 114),Z1337,Z1337⟩,⟨(R u44 Z2244 44),(R Z6340 u111 111),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3564,Z7697,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5046 u78 78) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5676 u100 100),Z1606,Z1606⟩,⟨(R Z2506 u108 108),Z6602,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4067 u29 29) u78 78) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,(R (R Z5224 u29 29) u93 93),Z777,Z777⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨(R Z2766 u118 118),Z6715,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4453,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5361 u100 100) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1899,(R Z5842 u114 114),Z1899,Z1899⟩,⟨(R u57 Z3033 57),(R Z6922 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R (R Z4814 u29 29) u93 93) u100 100),Z387,Z387⟩,⟨Z1177,(R Z5502 u115 115),Z1177,Z1177⟩,⟨Z2071,Z6144,Z2071,Z2071⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4960 u78 78) u114 114),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1384,(R Z5588 u100 100),Z1384,Z1384⟩,⟨(R u44 Z2266 44),Z6422,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3642,Z7777,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4260 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z810 u78 78),(R Z5257 u100 100),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1712,(R Z5752 u124 124),Z1712,Z1712⟩,⟨(R Z2848 u56 56),(R Z6754 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4595,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1062,(R Z5401 u124 124),Z1062,Z1062⟩,⟨Z1928,Z5974,Z1928,Z1928⟩,⟨(R u126 Z3205 126),(R (R Z6998 u28 28) u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R Z4842 u100 100),Z440,Z440⟩,⟨Z1222,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1222,Z1222⟩,⟨(R u121 Z2123 121),Z6212,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3446,(R (R Z7450 u28 28) u111 111),Z3446,Z3446⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4989 u78 78) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1434 84),Z5617,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2388 126),(R Z6496 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5288,Z873,Z873⟩,⟨Z1779,Z5785,Z1779,Z1779⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6839 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4693 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1107,(R (R Z5430 u29 29) u93 93),Z1107,Z1107⟩,⟨(R Z1973 u118 118),(R Z6018 u111 111),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3293 126),Z7075,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4866 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1296,(R (R Z5544 u29 29) u93 93),Z1296,Z1296⟩,⟨(R u44 Z2196 44),(R Z6284 u111 111),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3506,(R Z7589 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z654,(R Z5020 u78 78),Z654,Z654⟩,⟨Z1585,(R (R Z5658 u100 100) u115 115),Z1585,Z1585⟩,⟨(R u44 Z2459 44),(R Z6550 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3776⟩⟩,⟨⟨⟨Z156,(R (R Z4396 u29 29) u93 93),Z156,Z156⟩,⟨Z943,(R (R (R Z5328 u29 29) u93 93) u100 100),Z943,Z943⟩,⟨(R u44 Z1827 44),(R Z5812 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4773,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5471 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6076,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7153,Z3341,Z3341⟩⟩,⟨⟨Z529,(R Z4894 u115 115),Z529,Z529⟩,⟨Z1341,(R (R Z5565 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u44 Z2248 44),Z6360,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3572,(R Z7733 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),Z5195,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5682 u100 100) u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6610,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,(R (R (R Z5230 u29 29) u93 93) u115 115),Z790,Z790⟩,⟨(R u1 Z1677 1),(R Z5723 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6725,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z268,(R Z4478 u100 100),Z268,Z268⟩,⟨(R u84 Z1013 84),(R Z5371 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1905,(R (R Z5858 u114 114) u124 124),Z1905,Z1905⟩,⟨(R u121 Z3060 121),(R Z6936 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4818 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z5511 u29 29) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨Z3413,Z7346,Z3413,Z3413⟩⟩,⟨⟨Z574,(R (R (R Z4968 u29 29) u78 78) u93 93),Z574,Z574⟩,⟨Z1390,(R Z5594 u100 100),Z1390,Z1390⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6440 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3649,(R Z7824 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4286,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z5264,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5759 u124 124),Z1729,Z1729⟩,⟨(R u120 Z2853 120),Z6759,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4614 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u93 93),(R Z5413 u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u54 Z1940 54),Z5986,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3211,(R Z7019 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z4848 u100 100),Z459,Z459⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5531 u29 29) u93 93) u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2136,Z6236,Z2136,Z2136⟩,⟨Z3454,Z7463,Z3454,Z3454⟩⟩,⟨⟨Z606,(R (R Z4998 u78 78) u100 100),Z606,Z606⟩,⟨(R u126 Z1541 126),(R Z5630 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6508,Z2404,Z2404⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4379 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5296 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,(R Z5794 u124 124),Z1790,Z1790⟩,⟨(R u57 Z2946 57),(R (R Z6845 u28 28) u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4735 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R Z5444 u100 100),Z1116,Z1116⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R u126 Z3306 126),(R Z7085 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4870 u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1317,(R (R Z5550 u29 29) u93 93),Z1317,Z1317⟩,⟨Z2235,Z6304,Z2235,Z2235⟩,⟨Z3522,(R (R Z7594 u28 28) u111 111),Z3522,Z3522⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5027 u78 78) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1597,(R Z5663 u100 100),Z1597,Z1597⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6566 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3824⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4403 u29 29) u93 93) u115 115),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5333 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1836 44),(R Z5821 u124 124),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4785 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5480,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6100,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3355,Z7208,Z3355,Z3355⟩⟩,⟨⟨Z541,(R Z4927 u78 78),Z541,Z541⟩,⟨(R Z1362 u28 28),(R (R (R Z5570 u29 29) u93 93) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2252 44),Z6372,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3609,(R (R Z7738 u28 28) u111 111),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),Z5204,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R (R Z5687 u100 100) u114 114),Z1638,Z1638⟩,⟨(R (R Z2584 u52 52) u58 58),Z6632,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40332 ok40332)
