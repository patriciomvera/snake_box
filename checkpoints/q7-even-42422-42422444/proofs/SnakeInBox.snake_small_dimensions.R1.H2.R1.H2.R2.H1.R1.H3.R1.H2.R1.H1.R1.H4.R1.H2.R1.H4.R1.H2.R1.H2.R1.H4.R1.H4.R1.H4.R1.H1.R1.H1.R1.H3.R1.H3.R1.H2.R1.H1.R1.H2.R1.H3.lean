import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8191147086930162090010) (lf 57349)) (node (lf 53330676293661) (lf 963875879145439243) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823350956079) (lf 963864886713696300) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245099679) (lf 1035937873914544200) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1188989885118226438) (lf 3342673) (lf 1071957877524906022) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 117656200593419) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 8486484157588052852788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8486529217773582450784) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 810733703893778460) (lf 891820484265033796) (lf 5436219409)) (node (lf 4228243499) (lf 810733698726395932) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 855758702970912776) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416458901) (lf 1008905279020367879) (lf 12416458901) (lf 12416458901)) (node (lf 846776247694688404) (lf 8265123215508996046876) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232775721031) (lf 963875879145537600) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884026638398) (lf 855760900920426508) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204357) (lf 3309873) (lf 84669375381530) (lf 1204357)) (node (lf 106113677893777) (lf 963880277192015879) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028272) (lf 7379517383576880857140) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 119855223881804) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3342687) (lf 909828291610361904) (lf 1155085)) (node (lf 12416589991) (lf 119855223881739) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 9150666023434607001652) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 1117019159881777254) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812127763) (lf 981870490002604060) (lf 1071971067906162768) (lf 1812127763)) (node (lf 35737416622125) (lf 8264961085922410414108) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 105561572507706) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 999873891047030792) (lf 974899) (lf 974899))) (node (node (lf 981871590655615114) (lf 100059450884107) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642841239) (lf 9150620974244193681436) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 8486484164185122619456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 999876090070286348) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 936849888300892192) (lf 4630585349)) (node (lf 12013838499) (lf 117657073008716) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 864790089602433076) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 8412697199984778100822) (lf 1876195) (lf 1876195))) (node (node (lf 253963) (lf 3309935) (lf 999903583229689918) (lf 253963)) (node (lf 11745452195) (lf 1035953267681312868) (lf 11745452195) (lf 11745452195)) (node (lf 57730333810761) (lf 8855301946572114755638) (lf 57730333810761) (lf 57730333810761)) (node (lf 129757540335786) (lf 675614717875765256) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12147925139) (lf 94561892663307) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766673) (lf 7379562406379015110684) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353743) (lf 136347495530554) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 693631315408535564) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914386186389) (lf 1080963973643681803) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526455) (lf 8043600165833586163756) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1116998269160849472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 720658410730946582) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 828753601907441700) (lf 13221798021)) (node (lf 15369281699) (lf 9060728908) (lf 15369281699) (lf 15369281699)) (node (lf 55530236715075) (lf 963869282075770932) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603338648727093284) (lf 1080981566769725526) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433735) (lf 3473785) (lf 114361558171728) (lf 1433735)) (node (lf 97318390243469) (lf 1117024658312331376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1035927976699068470) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 765686709349597192) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10256777031044682629126) (lf 1080958476085461003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170915) (lf 8855337961075482624028) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 1035953265466703930) (lf 1794259) (lf 1794259)) (node (lf 206716307161192) (lf 7453250294686092181516) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596059) (lf 125353386082362) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 7896107278036934131756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701903) (lf 8265123239698251857992) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 891795196571336726) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3195179) (lf 101165405241370) (lf 548869)) (node (lf 87046201075363972919820304) (lf 1008911876090232839) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216672815) (lf 8855419034664868462636) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708908190) (lf 981902372551442508) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 13490069641) (lf 3178841) (lf 891803992664358950) (lf 13490069641)) (node (lf 11745419427) (lf 1008926169741606923) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497987) (lf 8412724202890844700724) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805726941383) (lf 9150621011627589025888) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 85771235573788) (lf 107759119564868) (lf 14026940557)) (node (lf 7449600047) (lf 8043591149838238384156) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8855473083357955145782) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363537) (lf 882780300735184904) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165808402580) (lf 1026919680147488820) (lf 101165808402580) (lf 101165808402580)) (node (lf 34638307581975) (lf 9150566931048665137180) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 1035933474257207360) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 891789697939456012) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335431) (lf 3473717) (lf 747685506053357600) (lf 1335431)) (node (lf 15100813457) (lf 1008916274136809479) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421881) (lf 8412535051706494795828) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490593) (lf 1117015860944044108) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81000834017453136398098442) (lf 3391845) (lf 891809489148756016) (lf 81000834017453136398098442)) (node (lf 828759099600830600) (lf 1026943867054456843) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852103) (lf 100060658876470) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642313) (lf 630578721601978376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 1026906483658555403) (lf 130849266532440) (lf 10403094675)) (node (lf 62126769446957) (lf 9150404801462079504412) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1008916274136809530) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 100064618446902) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 1116978477951549468) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549291054346977352) (lf 8412724209487914467392) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3547567) (lf 8191029990041315360788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 7453340377673756033056) (lf 2483200005)) (node (lf 15235080355) (lf 123154631229516) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8412580087702768582708) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 8412724221582542372950) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3441009) (lf 936856486981271620) (lf 647199)) (node (lf 26941055131661) (lf 1117018060974129252) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 7896107283534492270646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941677) (lf 693629115311538184) (lf 1941677) (lf 1941677))) (node (node (lf 10537312389) (lf 900814488306286603) (lf 10537312389) (lf 10537312389)) (node (lf 16174686353) (lf 8265006121918684200988) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1035945568885194810) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 8781370831999322030092) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 100064618856502) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622839) (lf 900814488306401324) (lf 16711622839) (lf 16711622839)) (node (lf 120410617757850) (lf 1026930672914759752) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293455) (lf 8191102048734865047574) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3342663) (lf 828755801064947750) (lf 188423)) (node (lf 12148121765) (lf 981902372551442443) (lf 12148121765) (lf 12148121765)) (node (lf 11953940559313576148996) (lf 1035926877187440692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741858980) (lf 9150593986731289870426) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1695919) (lf 3219847) (lf 122058139566174) (lf 1695919)) (node (lf 6936768500368374268044) (lf 136348502573176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 8265105215404137693238) (lf 14698537163) (lf 14698537163)) (node (lf 132507192058063) (lf 792708308187611144) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429642899) (lf 819754097288069172) (lf 14429642899) (lf 14429642899)) (node (lf 819754100241744018) (lf 981870486714155036) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134467) (lf 126452293746746) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477880) (lf 8781415867995595816972) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805829787) (lf 136347495383047) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 8486403088396713525292) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 981894678385999944) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326235) (lf 7674566195271317061658) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3375405) (lf 891797394520850458) (lf 286731)) (node (lf 106113677910173) (lf 1035933474257108999) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691372703) (lf 8855446056262632734764) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338137) (lf 1080981565829988428) (lf 6510338137) (lf 6510338137))) (node (node (lf 106507) (lf 3490139) (lf 999900283755282474) (lf 106507)) (node (lf 15503581351) (lf 1080983764853276679) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 1008905281033994292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108012517094375590) (lf 1117015861346893920) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 11879587985) (lf 900805696441352220) (lf 936857581124190278) (lf 11879587985)) (node (lf 16040468655) (lf 8855247889082935050268) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 900825483422728250) (lf 6375989319) (lf 6375989319)) (node (lf 141303419117745) (lf 8191246156226359771144) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 1080962875676033076) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 8855446047466539712540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 8265105220901695832128) (lf 122609976533143) (lf 122609976533143)) (node (lf 1157561459784024256) (lf 909804096448970764) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597579) (lf 3408183) (lf 828759099197227040) (lf 1597579)) (node (lf 1335331) (lf 1035937874518523976) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 981883680853540916) (lf 106115557105825) (lf 106115557105825)) (node (lf 140752589668512) (lf 1117018059967332428) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 702640716170477700) (lf 3359079) (lf 96764003287088) (lf 702640716170477700)) (node (lf 101166882275464) (lf 1035951066443415563) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933166964745) (lf 1080963973643714614) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906463915) (lf 7674512142180183867400) (lf 15906463915) (lf 15906463915))) (node (node (lf 12013723795) (lf 1080949679992307723) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 85767007715356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 1117002666804314170) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 6272586616372495335436) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 981884780365135883) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 8043591158634331406380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1008911878103760960) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8191246162823429537812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 855771897110446112) (lf 10000343173)) (node (lf 1351717) (lf 126450682920971) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 7896107282434980642868) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1008923972731666518) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 3359091) (lf 936857586492899398) (lf 1187975)) (node (lf 1351106279510458380) (lf 125352782102539) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 110514274869385) (lf 8486403093894271664182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 720650713075810312) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 963864887317676076) (lf 1220741) (lf 1220741)) (node (lf 3691421747) (lf 9150449837458353291292) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670224) (lf 1080983764853276730) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130743) (lf 7453232280287582666764) (lf 16712130743) (lf 16712130743))) (node (node (lf 846764701413179532) (lf 109960223064122) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 16711622837) (lf 1026915279751823404) (lf 16711622837) (lf 16711622837)) (node (lf 794701) (lf 109959619117128) (lf 794701) (lf 794701)) (node (lf 3227925) (lf 101165136805910) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3162443) (lf 855785095410728998) (lf 1237127)) (node (lf 15369412773) (lf 1026938369496236043) (lf 15369412773) (lf 15369412773)) (node (lf 15369576645) (lf 8043744285419708792884) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 9150612001129799385178) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3408255) (lf 8191246185913173721150) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 963870384271835190) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 936849886690279432) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 900818890580885556) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 1080949679992700956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14161584277) (lf 7896107289032050409536) (lf 14161584277) (lf 14161584277)) (node (lf 2105581) (lf 882806691430170636) (lf 2105581) (lf 2105581))) (node (node (lf 10671579287) (lf 900825483422728199) (lf 10671579287) (lf 10671579287)) (node (lf 12684992669) (lf 981879282807177260) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 9150593976835685220424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 747682206444732442) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3178801) (lf 8191291202118238208026) (lf 548899)) (node (lf 123708011454623) (lf 105562176995392) (lf 123708011454623) (lf 123708011454623)) (node (lf 864796144030826654) (lf 1026915281496997932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 1026940568519524428) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3211615) (lf 8191210146121038413866) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1117012562409111563) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1026919679543509044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 9150666049822886068324) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 85771235721244) (lf 999907975907491910) (lf 1204243)) (node (lf 12819226791) (lf 7084369465202851627036) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1008911876090232890) (lf 14027448519) (lf 14027448519)) (node (lf 9445818464107209818288) (lf 936823496263729160) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120407194837147) (lf 1116991672963498036) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957927) (lf 8855464061865049227292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 9150548936441364922432) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 8191291194421656813580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 855785095008075808) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 109960223506504) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545760) (lf 1080962874132086836) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 126452293746764) (lf 6913040483) (lf 6913040483))) (node (node (lf 139275) (lf 3228009) (lf 891817192172601406) (lf 139275)) (node (lf 10994466657705893576714) (lf 1117015861950873696) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120437257) (lf 7896071254737473241142) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 7010438362724686807048) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220629) (lf 1116978478823964700) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1035913683047759900) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461298454544) (lf 123151745384506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523817079) (lf 7453178237092054122508) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223397525) (lf 1026920777309929483) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639157) (lf 810742499382820908) (lf 12416639157) (lf 12416639157)) (node (lf 12765570287405265141786) (lf 8855473088855513284672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 6272586621870053474326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8781587015776552484896) (lf 11074117765)) (node (lf 55528894275589) (lf 136347495530503) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 8486403092794760036404) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339076) (lf 8855473100950141190230) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302667) (lf 3375481) (lf 1071965575314260038) (lf 1302667)) (node (lf 97318390292621) (lf 126452897923174) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 963870381587398710) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574799) (lf 828753600028393480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925125) (lf 1008900880973791239) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1035951066443415610) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 8781397853597086302220) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4228128799) (lf 117656804573242) (lf 4228128799) (lf 4228128799)) (node (lf 2039993) (lf 7896071249239915102252) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 8486466154184659615816) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 855766398478565398) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188959098322862084) (lf 3211601) (lf 936849888703545382) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 1080981565829988363) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 9150548929844295155764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365607) (lf 1035947769519194202) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288473609) (lf 117656804573195) (lf 8191291221909447508030) (lf 3288473609)) (node (lf 3288719399) (lf 8412490002516081475612) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 9150566945342316298294) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 1071957875511640072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416376981) (lf 98965375254580) (lf 12416376981) (lf 12416376981)) (node (lf 103915996881045) (lf 8412679153700431380508) (lf 103915996881045) (lf 103915996881045)) (node (lf 1605780) (lf 8486403099391829803072) (lf 1605780) (lf 1605780)) (node (lf 69826438225983) (lf 101164465848332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 105558217064459) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 1080958476085723180) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195679) (lf 9150611991234194735176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 765696604954247194) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 855785094605422618) (lf 90117)) (node (lf 10625612834976808796176) (lf 963875882702389312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973774) (lf 9150666034429723279432) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1122437) (lf 3162451) (lf 855775194571587622) (lf 1122437)) (node (lf 10847144907794593103878) (lf 117657073336406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 8855419039062914973748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 8855464099248444571744) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731940489) (lf 810733698323546123) (lf 891820485338775620) (lf 9731940489)) (node (lf 7449468971) (lf 7084360458003596869660) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1008906380545622070) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792259289136) (lf 7305793433487435923464) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12416360585) (lf 1008905281637974068) (lf 12416360585) (lf 12416360585)) (node (lf 846777897163456660) (lf 8412697168098940895260) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232775720983) (lf 981890277923455040) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884494345342271550) (lf 8191210129628363997196) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335429) (lf 3375413) (lf 8781650062872800903194) (lf 1335429)) (node (lf 123705863938193) (lf 963880280480464968) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028256) (lf 819754093328646196) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738332016672) (lf 1026943867054456908) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 101166881636400) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 119856096591962) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964805) (lf 1080962875072053300) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 7305541231908302716936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570224147) (lf 1008892084880637959) (lf 999913473465630800) (lf 5570224147)) (node (lf 62125695688749) (lf 8412535038512355262492) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040714443) (lf 109956263641146) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 1071931485487693832) (lf 811059) (lf 811059))) (node (node (lf 981871590588432522) (lf 864791193073483830) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 100617327796375) (lf 1035913684658733084) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 8855419045659984740416) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 8781650055176219508748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3277119) (lf 101165807894560) (lf 1409392645)) (node (lf 15235063971) (lf 119852807847947) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 7896071253637961613364) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 8486484176279750525014) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 3342703) (lf 104465953521726) (lf 385035)) (node (lf 783720904639398026) (lf 1080989262411497479) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933703852041) (lf 9150449851752004452406) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857051963562) (lf 7010456377123196321800) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1220755) (lf 864785690750451723) (lf 1220755) (lf 1220755)) (node (lf 132504104607917) (lf 864776895462899740) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 8456339514) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800663) (lf 8781343810401557757964) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386186381) (lf 1116992771199516679) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184567) (lf 8264961094718503436332) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 963880277192048712) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211535) (lf 7305649325995941199894) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 101166076461092) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 8456339467) (lf 99517413499043) (lf 99517413499043)) (node (lf 55530505183301) (lf 981883680853688372) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 8412724223781565628506) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 3506553) (lf 122058139484248) (lf 1695879)) (node (lf 103915728511117) (lf 131950456062064) (lf 103915728511117) (lf 103915728511117)) (node (lf 50033081294923) (lf 1080963973643862070) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 765686710423339016) (lf 16175194343) (lf 16175194343))) (node (node (lf 10256777044239291965446) (lf 1116987273641295883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170899) (lf 9150485866255372320796) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 1080989262411497530) (lf 1728707) (lf 1728707)) (node (lf 206716307161176) (lf 765688908372852748) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228112407) (lf 125351036928011) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 8043681230626878980140) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701855) (lf 8412697192288196706376) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 999881586957287446) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 7453340374375221149722) (lf 155655)) (node (lf 10625756967207516225552) (lf 1008911878707740736) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96111964126363120197550110) (lf 9150566939844758159404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 1008923970718318668) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 13490069641) (lf 3227993) (lf 999890383050309670) (lf 13490069641)) (node (lf 12282290339) (lf 1008926172627337306) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 8486511179185817124916) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 1035951068054077536) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 10805715081) (lf 864776899422322716) (lf 909835982286176326) (lf 10805715081)) (node (lf 11879702699) (lf 8264952078723155656732) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1035927978309894198) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363505) (lf 7453376393276635529224) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165137297544) (lf 1026919677798285323) (lf 101165137297544) (lf 101165137297544)) (node (lf 65424633159703) (lf 981870489130188828) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1080969471202000960) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952545) (lf 8191246158425383026700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3506485) (lf 7010528447911373914144) (lf 1597575)) (node (lf 15101075617) (lf 1008916276754251848) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421873) (lf 864790088797077556) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 123153758814284) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95118293082253) (lf 3424613) (lf 891809490222497840) (lf 95118293082253)) (node (lf 101166882275492) (lf 1026943869671735392) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874311) (lf 981884780365168694) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 5534689829625983565832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 1035913685262712860) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 819740902544556060) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 1026930672914726970) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 675616915825278988) (lf 2023635) (lf 2023635))) (node (node (lf 2214830107) (lf 963870384875814966) (lf 2214830107) (lf 2214830107)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248486510664) (lf 8486511185782886891584) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 7674701306558673305632) (lf 4630683653)) (node (lf 12013887651) (lf 125353386082380) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 8855301945472603127860) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 8486511197877514797142) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 3457393) (lf 107764488273988) (lf 647215)) (node (lf 24741897609229) (lf 1117018059967332363) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754491495030974873608) (lf 8043681236124437119030) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16175177957) (lf 693629116385280008) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147990677) (lf 94567060308012) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607889) (lf 8412580074508629049372) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670280) (lf 1008926169741606970) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701413228692) (lf 100064014286859) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526453) (lf 94563100737580) (lf 12953526453) (lf 12953526453)) (node (lf 794715) (lf 1035937872303718472) (lf 794715) (lf 794715)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3424585) (lf 765703203097755686) (lf 319495)) (node (lf 11611185285) (lf 1008923973335646294) (lf 11611185285) (lf 11611185285)) (node (lf 13490495683) (lf 1080962874132234292) (lf 13490495683) (lf 13490495683)) (node (lf 125909249589412) (lf 1008926171754922074) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 130854232637544) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 136348771008632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 8412679167994082541622) (lf 14698504387) (lf 14698504387)) (node (lf 132507192058031) (lf 855785093397463048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 819754091852234763) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 1008892084881031196) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 131949851967546) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477880) (lf 7674638245168773726220) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805829783) (lf 136348770959418) (lf 10805829783) (lf 10805829783)) (node (lf 12953559197) (lf 8855337969871575646252) (lf 12953559197) (lf 12953559197)) (node (lf 69825364418639) (lf 8412724213885960978504) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 720660608680460314) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 7674755346455666966554) (lf 548875)) (node (lf 123705863954589) (lf 1035933474257109003) (lf 123705863954589) (lf 123705863954589)) (node (lf 105565935550638) (lf 9150593961442522431532) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338129) (lf 1117010363385823308) (lf 6510338129) (lf 6510338129))) (node (node (lf 221195) (lf 3178845) (lf 101166479114282) (lf 221195)) (node (lf 15503646887) (lf 1080983764853276683) (lf 15503646887) (lf 15503646887)) (node (lf 127008023044291) (lf 8486529193584326639668) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720617126) (lf 8855473108646722584676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027071633) (lf 900805692213133323) (lf 999907975236354118) (lf 14027071633)) (node (lf 11745452199) (lf 9150395794262824747036) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 105558217064506) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837136) (lf 891787499989942280) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 50031738724379) (lf 1080962874132037643) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512780695877238806) (lf 9150593952646429409308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068439) (lf 8412679173491640680512) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 8191264172823892541452) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7674638256163890004000) (lf 1335443)) (node (lf 2617548835) (lf 1080973870792310856) (lf 2617548835) (lf 2617548835)) (node (lf 141300197630113) (lf 1008905279020417076) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 125352782102604) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 774698310208405636) (lf 3408231) (lf 1071953475720118320) (lf 774698310208405636)) (node (lf 101166882259080) (lf 1080987064931844192) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259986953) (lf 1116992771199549494) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 666607517547266056) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 1116978477548142599) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 981870486714007580) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 109959619084346) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 6493947545257412608012) (lf 1728691) (lf 1728691))) (node (node (lf 2214830101) (lf 1008906381149601846) (lf 2214830101) (lf 2214830101)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087579) (lf 8486529200181396406336) (lf 6376087579) (lf 6376087579)) (node (lf 3260681) (lf 891794097059708948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 891800693055733792) (lf 11074084997)) (node (lf 29140078338083) (lf 126453166161996) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 8043681235024925491252) (lf 13624729795) (lf 13624729795)) (node (lf 57731139264549) (lf 8486529212276024311894) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302673) (lf 3391859) (lf 108863999901766) (lf 1302673)) (node (lf 1351104630041640972) (lf 1080990363466727526) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614601) (lf 8855337975369133785142) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574823) (lf 720650714149552136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1482901) (lf 963864884028997643) (lf 1482901) (lf 1482901)) (node (lf 3959857203) (lf 864776898818342940) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1117012562409111610) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781975) (lf 747674509863337996) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302559) (lf 109955995090955) (lf 1302559) (lf 1302559)) (node (lf 1581241) (lf 94566456180780) (lf 1581241) (lf 1581241)) (node (lf 794653) (lf 8043744296414825070664) (lf 794653) (lf 794653)) (node (lf 3277077) (lf 999900282413105174) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3195211) (lf 882806693175001126) (lf 1368199)) (node (lf 15369281669) (lf 1035945571099918422) (lf 15369281669) (lf 15369281669)) (node (lf 13490495621) (lf 8265105214304626065460) (lf 13490495621) (lf 13490495621)) (node (lf 61029942616135) (lf 1026940570264436826) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473613) (lf 3441023) (lf 891817186803892286) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 774704902915325980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 8265123229802647207990) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 101164197281800) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 900818886352863243) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347742228) (lf 1116978477548535836) (lf 169328347742228) (lf 169328347742228)) (node (lf 1720516) (lf 8043681241621995257920) (lf 1720516) (lf 1720516)) (node (lf 2105533) (lf 909828289194442764) (lf 2105533) (lf 2105533))) (node (node (lf 12819095707) (lf 900825487650652224) (lf 12819095707) (lf 12819095707)) (node (lf 864795044384964764) (lf 1008900880974053420) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 105785658228184424395685918) (lf 1008916276150272072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 936833391868379162) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 105561572507659) (lf 10805813393) (lf 10805813393)) (node (lf 105015575691422) (lf 9150620983040286703660) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 1035947767908483148) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 3244383) (lf 855777394668585002) (lf 1269899)) (node (lf 11879637157) (lf 1117012563684425818) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489772093574) (lf 8855473082258443518004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 1080989263351119972) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 8781650087062056714310) (lf 1543675923)) (node (lf 16040452263) (lf 7379517370382741323804) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1026926274868150330) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731607728) (lf 999873890375893000) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407060603027) (lf 98965107228724) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 9150611967044938924060) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 963875881829974080) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 8781587004781436207116) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3440955) (lf 882806692772347936) (lf 872488965)) (node (lf 6644097059) (lf 109960491941960) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595480224) (lf 1116991671687921716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806339) (lf 1117024657037197388) (lf 6778806339) (lf 6778806339))) (node (node (lf 253969) (lf 3342697) (lf 909831590682116158) (lf 253969)) (node (lf 10994520702000933650442) (lf 1117015860944044043) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333745221) (lf 8043645207327418089526) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857723248842) (lf 7305586267904576503816) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 29139004465171) (lf 85770362912779) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1080949679992553500) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461164236816) (lf 125351037075514) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121147495) (lf 7674539165976971395084) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397517) (lf 1026920779927552054) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639157) (lf 7084369473998944649260) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 9150620994035402981440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 693636811892932630) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 87967910264864) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 136348502523980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 8855337974269622157364) (lf 15235375299) (lf 15235375299)) (node (lf 1603338648727339044) (lf 9150621006130030886998) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1433739) (lf 3408249) (lf 936859785516154954) (lf 1433739)) (node (lf 103915460059301) (lf 126452293746699) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514207752328) (lf 981884780365316150) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574767) (lf 7305658325498614562824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 1008900883591462956) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 8265042150715703230492) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 1080987063388209210) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 117653516009483) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 8043645201829859950636) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 8855401035659521736776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 8191210135125922136086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 101166210547750) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1117010363385823239) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 963869284760207412) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 9150666044325327929434) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957257) (lf 123154362793995) (lf 936853183077679166) (lf 5435957257)) (node (lf 4228259887) (lf 9150359765465805717532) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 981884782781349942) (lf 5436448781) (lf 5436448781)) (node (lf 62129454063665) (lf 7305766411889671651336) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805764233) (lf 963869285364187188) (lf 10805764233) (lf 10805764233)) (node (lf 846777897163571364) (lf 8486466129995403804700) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 8855337980866691924032) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640414) (lf 7305766414088694906892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966841503) (lf 105562445021248) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 1116987273641558060) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162959) (lf 1026930674659786824) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 8191120065332397817882) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 909828290133966874) (lf 155653)) (node (lf 10625756950164884652048) (lf 981890277923356683) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705583) (lf 8412697176895033917484) (lf 69823216705583) (lf 69823216705583)) (node (lf 8265145767599913156766) (lf 1080973870188331080) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13490004101) (lf 3359063) (lf 8191210143922015158310) (lf 13490004101)) (node (lf 10847144912192639614982) (lf 1008926169741606919) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 9150566944242804670516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118569510) (lf 1026943868799320160) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10805715085) (lf 819740903148535836) (lf 936856480538820676) (lf 10805715085)) (node (lf 4228243495) (lf 7379508363183486566428) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 8855464076158700388406) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107217) (lf 7674728314962298044424) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 828750302433935496) (lf 1008905279020367883) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1499191) (lf 8486484144393913319452) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1008911876090331200) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 855760901994168332) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597573) (lf 3391797) (lf 828753601639006240) (lf 1597573)) (node (lf 123708011454621) (lf 963880277192015883) (lf 123708011454621) (lf 123708011454621)) (node (lf 1441187619047604256) (lf 8043600170231632674868) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 1035951066443415628) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 999900284157935664) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1026943867054456839) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 864791188308705334) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 7674476113383164837896) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5570256915) (lf 1008892084880637963) (lf 8781650092559614853200) (lf 5570256915)) (node (lf 62126769446959) (lf 8486322014807327686684) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 963880277192015930) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 6272568601973985820684) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 864791188308672523) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 9150666010240467468316) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 9150566950839874437184) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 1071933684510949388) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3309887) (lf 999900283084193824) (lf 2483134469)) (node (lf 11476983971) (lf 119856096297036) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 8043645206227906461748) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 8855419057754612645974) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 3375473) (lf 891820490707484740) (lf 647179)) (node (lf 1417261) (lf 1080989263955099748) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 864791192469504054) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974509) (lf 7305604282303086018568) (lf 1974509) (lf 1974509))) (node (node (lf 10537312403) (lf 900814488306286599) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 7896071240443822080028) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 1008923970718318650) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 828750301761896460) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521223348365) (lf 1116992772206690358) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515703) (lf 8412535047308448284716) (lf 1515703) (lf 1515703)) (node (lf 122060489244826) (lf 981894675969966152) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3260743) (lf 891802892078989348) (lf 1105927)) (node (lf 125905692565667) (lf 9329164364) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715013) (lf 1008905279020564532) (lf 55530236715013) (lf 55530236715013)) (node (lf 130307497435301) (lf 8486511200076538052698) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 3539321) (lf 12348883032) (lf 1433759)) (node (lf 130304007577741) (lf 131949851967499) (lf 130304007577741) (lf 130304007577741)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194319) (lf 7305703361494888349704) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279781031942) (lf 1116987274916986924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 900805695837372444) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 125352782102586) (lf 1728659) (lf 1728659)) (node (lf 206716307046488) (lf 8191120057635816423436) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375596055) (lf 126450682773515) (lf 6375596055) (lf 6375596055)) (node (lf 11584834533905444192282) (lf 8265042159511796252716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909938767) (lf 8855419050058031251528) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 82470352125974) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 7674701303260138422298) (lf 548871)) (node (lf 10625756967207516209168) (lf 1008911876090232843) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96114251522628260181950494) (lf 981879285223211052) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 1026938369496236108) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1646729) (lf 3277145) (lf 91266445148198) (lf 1646729)) (node (lf 15503515811) (lf 1026940568519524363) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 8855446060660679245876) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720846502) (lf 9150666047623862812768) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456905) (lf 864776894657298443) (lf 909835983359918150) (lf 11879456905)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1080963974583681078) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 7674737322161552801800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165808402568) (lf 1035926879402246196) (lf 101165808402568) (lf 101165808402568)) (node (lf 11437260579116744491030) (lf 8412724189696705167388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631495) (lf 1116998268757835840) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952513) (lf 891789699013197836) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3522869) (lf 765699903489130528) (lf 1204363)) (node (lf 123708011454609) (lf 1008916277022687304) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 900818886352912436) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668560) (lf 1035953265466703948) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293049477) (lf 3457381) (lf 936845485422542896) (lf 95118293049477)) (node (lf 96768164659336) (lf 1035951066443415559) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120453641) (lf 1008906378532044854) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960227) (lf 5903624711100845686792) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161191059) (lf 1035913683047514123) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 864776894657544220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 1035937872303685690) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023603) (lf 8781325796003048243212) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 963870381587218443) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 7379508371979579588652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900407449987498056) (lf 8855446067257749012544) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178761) (lf 7453340371076686266388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 855771896036704288) (lf 4630814725)) (node (lf 15235113123) (lf 125351037075467) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 864790092957876276) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 8855446079352376918102) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1117018061242564708) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527523827993837576) (lf 8265042165009354391606) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175177901) (lf 828750301493461000) (lf 16175177901) (lf 16175177901))) (node (node (lf 1286293) (lf 94563100622859) (lf 1286293) (lf 1286293)) (node (lf 8855301943827497320592) (lf 8486367050803601473564) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322158224) (lf 1026940568519524410) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791))) (node (node (lf 846764701413228684) (lf 105562176487482) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526453) (lf 981879282807029804) (lf 12953526453) (lf 12953526453)) (node (lf 745549) (lf 1080973869248512072) (lf 745549) (lf 745549)) (node (lf 3178773) (lf 855785094336987158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3457353) (lf 828759099599880230) (lf 581639)) (node (lf 15369347237) (lf 1008923970718318603) (lf 15369347237) (lf 15369347237)) (node (lf 125907571876035) (lf 1116991671688069172) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 8486529214475047567450) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 3359103) (lf 7674728344649111994430) (lf 1187857)) (node (lf 8707655931444491223180) (lf 6641602571436743295004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981897982089117834) (lf 8486466144289054965814) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 882806691161735176) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429905047) (lf 98959939239947) (lf 14429905047) (lf 14429905047)) (node (lf 169328347856932) (lf 1026906483658948636) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 136347898544186) (lf 14698569923) (lf 14698569923)) (node (lf 16712122552) (lf 792710506137124876) (lf 16712122552) (lf 16712122552))) (node (node (lf 12819112095) (lf 9060728890) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 900814491930394668) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418591) (lf 8486511190180933402696) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178785) (lf 6272640667264605274138) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 909811793030365210) (lf 286739)) (node (lf 12953329823) (lf 1080969471201902603) (lf 12953329823) (lf 12953329823)) (node (lf 105565935550622) (lf 1008900882987483180) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338081) (lf 117656200593484) (lf 6510338081) (lf 6510338081))) (node (node (lf 352267) (lf 3277149) (lf 7305766430581369323562) (lf 352267)) (node (lf 127005875298467) (lf 1080983766665396314) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 8855464075059188760628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 9150621013826612281444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 85770967285788) (lf 108858631192646) (lf 14027202705)) (node (lf 12819226795) (lf 810733703289798684) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 963875879145439290) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 909801898499457032) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85231410240267290920763402) (lf 1116991672695062580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503480342) (lf 1008892086894460956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951430) (lf 8486466149786613104704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 909804097522712588) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3522871) (lf 792721502327144480) (lf 1597587)) (node (lf 2885984291) (lf 1080973871060746312) (lf 2885984291) (lf 2885984291)) (node (lf 7121298999747529801888) (lf 1026919677798334516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589553824) (lf 1080990361923141708) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 774704907479523466) (lf 3424615) (lf 999895881279586352) (lf 774704907479523466)) (node (lf 1400875) (lf 1080987063388209163) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 7379562420672666271798) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878251) (lf 8191020976244990836744) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 1116978478555529244) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 1008892084880883740) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 117653516156986) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 828747003226963980) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1946329101) (lf 1008906378532012043) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651826838) (lf 8412526040109193527340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586587) (lf 8855464081656258527296) (lf 6107586587) (lf 6107586587)) (node (lf 3293449) (lf 999880487445659668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 891800694129475616) (lf 13221568645)) (node (lf 55528894275619) (lf 131950455947340) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 8265042163909842763828) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 8855464093750886432854) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1433745) (lf 3424627) (lf 999907981276201030) (lf 1433745)) (node (lf 97318390292645) (lf 1117019160485757030) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 9150485880549023481910) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856897103) (lf 7305649318299359805448) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10537312389) (lf 981879282806915079) (lf 10537312389) (lf 10537312389)) (node (lf 3557187619) (lf 900805692481929244) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898621072) (lf 119855223881786) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577781943) (lf 8191102043237306908684) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846491) (lf 5100748811) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 7379562415175108132908) (lf 16711688377) (lf 16711688377)) (node (lf 630813) (lf 8265105225299742343240) (lf 630813) (lf 630813)) (node (lf 3162391) (lf 101165136936982) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3391821) (lf 891813892429758502) (lf 1630343)) (node (lf 99517413499013) (lf 1035945571368353878) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 8412679166894570913844) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 8855473103149164445786) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957261) (lf 3473791) (lf 909831585313407038) (lf 5435957261)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 8412697182392592056374) (lf 5167996941) (lf 5167996941)) (node (lf 62129856913489) (lf 999900281473581064) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805764245) (lf 98965106819124) (lf 10805764245) (lf 10805764245)) (node (lf 103916265447573) (lf 85770363306012) (lf 103916265447573) (lf 103916265447573)) (node (lf 1720468) (lf 8265042170506912530496) (lf 1720468) (lf 1720468)) (node (lf 1941693) (lf 936849886958714892) (lf 1941693) (lf 1941693))) (node (node (lf 14966579355) (lf 900825487919087680) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 1026915279751970860) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 8486529204579442917448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 7010528444612839030810) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 8781587012478017601562) (lf 1106053)) (node (lf 12953329821) (lf 109960223096904) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 1035922480751755308) (lf 1581121) (lf 1581121)) (node (lf 6510288929) (lf 1080983764853276748) (lf 6510288929) (lf 6510288929))) (node (node (lf 1400971) (lf 3277151) (lf 891806190613872682) (lf 1400971)) (node (lf 12416508069) (lf 119855223881735) (lf 12416508069) (lf 12416508069)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 9150666050922397696102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812111379) (lf 963856087935844363) (lf 1071965570348154950) (lf 1812111379)) (node (lf 16040583343) (lf 819740899189112860) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1035933474257109050) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011597390000) (lf 74773770731528) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 711654513434574986) (lf 98964502642699) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 135802505339063) (lf 1026906485403975708) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 8265123235300205346880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3252619) (lf 76972793987084) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 891813892027105312) (lf 1409359877)) (node (lf 11208532131) (lf 117656804573260) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933327044768) (lf 98964502691892) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806307) (lf 131949851967564) (lf 6778806307) (lf 6778806307))) (node (node (lf 385041) (lf 3244399) (lf 936853188446388286) (lf 385041)) (node (lf 11745468587) (lf 123154363039840) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 8265006136212335362102) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857723248810) (lf 675614716802023432) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1243008891726479364) (lf 810742494416699403) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11879686289) (lf 1116978477548388380) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 126450682921018) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 693631314334793740) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914654638235) (lf 1035927978913873974) (lf 103914654638235) (lf 103914654638235)) (node (lf 136901614297269) (lf 7379517379178834346028) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 1035933475868033088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7305631311597431685142) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 1071944679627096096) (lf 11074183301)) (node (lf 11611185315) (lf 136347495530507) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 9150485879449511854132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 1035945570495938646) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1695883) (lf 3424633) (lf 114361558040656) (lf 1695883)) (node (lf 95119232770189) (lf 126453166358630) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362699792520) (lf 1008906378532192310) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438291535) (lf 747672310840082440) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 47832447049751) (lf 1008900880973791243) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405331) (lf 8412616103305648078876) (lf 3691405331) (lf 3691405331)) (node (lf 12470404365078690807826) (lf 1117015860944044090) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440295513) (lf 7010528436916257636364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2080595991) (lf 119856096297018) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 8265006130714777223212) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 9150548940839411433544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 855766399552307222) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205138888510980100) (lf 3260753) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1117010364392734806) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 8265123228703135580212) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 1080983765792981082) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 774704900767711243) (lf 999903577189843006) (lf 3288604689)) (node (lf 7449485359) (lf 774704906270769180) (lf 7449485359) (lf 7449485359)) (node (lf 5167947789) (lf 8412724203990356328502) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792662138960) (lf 855758701897170952) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416458903) (lf 981883683873701940) (lf 12416458903) (lf 12416458903)) (node (lf 846777897163571348) (lf 8855401011470265925660) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775721043) (lf 9150485886046581620800) (lf 52232775721043) (lf 52232775721043)) (node (lf 1720444884563640382) (lf 7453340366678639755276) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 963875879145439239) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 94566456328236) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162911) (lf 8855473093253559795784) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211559) (lf 828759098794573850) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 936849887898239002) (lf 286725)) (node (lf 10625756967207516225564) (lf 981890281211904064) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823216705567) (lf 8486484153190006341676) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708973726) (lf 1117002667207360584) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1187977) (lf 3424599) (lf 891803991590617126) (lf 1187977)) (node (lf 88859811120685952352403462) (lf 1008926172358901850) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 981883683269722164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 8855473106447699329120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456909) (lf 85765799510027) (lf 936856481612562500) (lf 11879456909)) (node (lf 7449468967) (lf 810733699934355484) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1026920779055136822) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 882780299661443080) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87970997764232) (lf 1008905281906409524) (lf 87970997764232) (lf 87970997764232)) (node (lf 30239992635415) (lf 8855419025868775440412) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 1026926274868248640) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018081) (lf 7453376395475658784780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204359) (lf 3424565) (lf 747685504979615776) (lf 1204359)) (node (lf 12953329809) (lf 981894678989979720) (lf 12953329809) (lf 12953329809)) (node (lf 175926222913568) (lf 8264961099116549947444) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 1080987063388209228) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 101166881767472) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 1026943869403299936) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 900819985864540214) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 630578720528236552) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 1008892087766876188) (lf 122052770775128) (lf 10134659219)) (node (lf 35737416605713) (lf 8855256896282189807644) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 981894675969933370) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 7010438364923710062604) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236565) (lf 900819990092513334) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322663) (lf 1080949680932519964) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769417) (lf 981890280339488832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 101165808025632) (lf 4630618117)) (node (lf 12013854883) (lf 123151745384459) (lf 12013854883) (lf 12013854883)) (node (lf 5570601027) (lf 8265006135112823734324) (lf 5570601027) (lf 5570601027)) (node (lf 1892579) (lf 981902374967394390) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3408241) (lf 909834889216999492) (lf 385055)) (node (lf 26941055131685) (lf 1080989262411497483) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 900819986133090358) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 7674539163777948139528) (lf 1941733) (lf 1941733))) (node (node (lf 12147925139) (lf 900814492534374444) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 8043645193033766928412) (lf 16174817457) (lf 16174817457)) (node (lf 132505178546321) (lf 1026938369496236090) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798679) (lf 720652912099065868) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638221) (lf 1116992771199516683) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622839) (lf 864785690750566444) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 1008916274136842312) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3293511) (lf 90166933520420) (lf 73735)) (node (lf 125906229436579) (lf 981902375571374166) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953832472922519257092) (lf 1026919677798481972) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757741859012) (lf 8855446081551400173658) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1695903) (lf 3187075) (lf 130854232637528) (lf 1695903)) (node (lf 130303739076749) (lf 136347898544135) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175202411205714526218) (lf 100064014467126) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194287) (lf 792708307113869320) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282159251) (lf 94566456066059) (lf 12282159251) (lf 12282159251)) (node (lf 12282388627) (lf 963856087936237596) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1117019159478976570) (lf 14698602707) (lf 14698602707)) (node (lf 17181909238) (lf 765688909446594572) (lf 17181909238) (lf 17181909238))) (node (node (lf 6375858207) (lf 131948912001035) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 8412616112101741101100) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 9150566955237920948296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 855768597501820954) (lf 155659)) (node (lf 10805829789) (lf 1026926274868150283) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372719) (lf 8486511174787770613804) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 1035945568885194828) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3342681) (lf 909828291207708714) (lf 1138699)) (node (lf 12282355879) (lf 1035947767908483083) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 9150593965840568942644) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 1080987064327864416) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14026940553) (lf 864776899690758172) (lf 936857580050448454) (lf 14026940553)) (node (lf 12819243183) (lf 8486313007608072929308) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1116992771602710582) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 891787498916200456) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101165808386184) (lf 1035926877187244043) (lf 101165808386184) (lf 101165808386184)) (node (lf 11437512784544503578662) (lf 8486511165991677591580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068487) (lf 105561572606016) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248821441) (lf 8781541968785162420236) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335435) (lf 3359031) (lf 8781415878990712094752) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1026930675263766600) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171377) (lf 98961147248692) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709957996704) (lf 1080989262411497548) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 8191291214212866113584) (lf 6346382602072256233604)) (node (lf 101166211170440) (lf 1035951068658057312) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745223) (lf 1026920777309962294) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960203) (lf 7305577260705321746440) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403111059) (lf 1080949681536499740) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 900805692213379100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 1080973869248479290) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 6125012663782550487052) (lf 1859795) (lf 1859795))) (node (node (lf 1946378261) (lf 981884783385329718) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 810742496027377708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956297288) (lf 9150593972437638709312) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 891794095985967124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 8191210140623480274976) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 126452897726540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 900818886621462580) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 9150593984532266614870) (lf 1859747) (lf 1859747))) (node (node (lf 1187979) (lf 3539313) (lf 1071964475802632260) (lf 1187979)) (node (lf 1351106279510458404) (lf 125353386295396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912455614661) (lf 8412616117599299239990) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 7305631303900850290696) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925125) (lf 94567328743468) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1035947767908483130) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130775) (lf 7305658327697637818380) (lf 16712130775) (lf 16712130775))) (node (node (lf 846763051944411276) (lf 105557411708939) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515701) (lf 1008900880973905964) (lf 1515701) (lf 1515701)) (node (lf 745501) (lf 1117002666804346952) (lf 745501) (lf 745501)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122439) (lf 3490121) (lf 8781442903887011250214) (lf 1122439)) (node (lf 12148056197) (lf 1026938371845161046) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 98964502839348) (lf 15369543875) (lf 15369543875)) (node (lf 129757741613220) (lf 8855464095949909688410) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1140957193) (lf 3383707) (lf 891817185730150462) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 774704901707366428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 891813890416492552) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 864790088797028363) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856916) (lf 1035913683047907356) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 900825483691229248) (lf 14698569875) (lf 14698569875)) (node (lf 17181909176) (lf 8191147079233580695564) (lf 17181909176) (lf 17181909176))) (node (node (lf 14966595743) (lf 8456192011) (lf 14966595743) (lf 14966595743)) (node (lf 12685058205) (lf 963864884029259820) (lf 12685058205) (lf 12685058205)) (node (lf 105784551419033653416149022) (lf 8855446071655795523656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 936833390794637338) (lf 548883)) (node (lf 15100813471) (lf 1116998269764829248) (lf 15100813471) (lf 15100813471)) (node (lf 105565935485086) (lf 8855464070661142249516) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332690018385) (lf 1008926169741606988) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 614411) (lf 3162463) (lf 855777393594843178) (lf 614411)) (node (lf 127005875364007) (lf 1117012563415990362) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 9150611980239078457396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1035953267077333092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7674638256168252833928) (lf 85767007469579) (lf 1071965570348023878) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 819740897981153308) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 981890277923356730) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 936823495189987336) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 1116991671687872523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 8486529180390187106332) (lf 105015777091763) (lf 105015777091763)) (node (lf 999917328870719638) (lf 8855401031261475225664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3359035) (lf 8781442900588476366880) (lf 1597603)) (node (lf 2886000675) (lf 1117002667811340360) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 1035926877187293236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1117019159478976588) (lf 1859683) (lf 1859683))) (node (node (lf 774704907278172292) (lf 3457383) (lf 882809992917844030) (lf 774704907278172292)) (node (lf 90067113590792198824411146) (lf 1117015860944044039) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 864791189114060854) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040681643) (lf 666607518621007880) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 1116978477548142603) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 1026906483658801180) (lf 16174686383) (lf 16174686383)) (node (lf 101553901283135817486237712) (lf 119852807847994) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023543) (lf 7010456379322219577356) (lf 2023543) (lf 2023543))) (node (node (lf 10477894764999764770828) (lf 1026920779659116598) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288719541) (lf 8486313016404165951532) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 1026926276613275712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 81370840498196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 936836690403262496) (lf 10000375941)) (node (lf 55528894341157) (lf 131948912148491) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8412616116499787612212) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 1026938371241181270) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695889) (lf 3252619) (lf 108864000032838) (lf 1695889)) (node (lf 103915728511147) (lf 1117019160754192486) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362699792580) (lf 900819989488533558) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129856897071) (lf 738665111585325064) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147990677) (lf 981879286095626284) (lf 12147990677) (lf 12147990677)) (node (lf 3557187603) (lf 7896107269240841109532) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1026943867054456890) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 747674510937079820) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846487) (lf 9328754746) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 864785691555921964) (lf 16711688377) (lf 16711688377)) (node (lf 1567305452923486236) (lf 8412679177889687191624) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3211543) (lf 7305766419586253045782) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3178833) (lf 909828290939273254) (lf 1122313)) (node (lf 125905692565637) (lf 1080981567373705302) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 8486466143189543338036) (lf 15369543813) (lf 15369543813)) (node (lf 57731273252903) (lf 9150621008329054142554) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 3539327) (lf 936853182003937342) (lf 2214731785)) (node (lf 3288719403) (lf 8264916049926136627228) (lf 3288719403) (lf 3288719403)) (node (lf 5436448837) (lf 8855419040162426601526) (lf 5436448837) (lf 5436448837)) (node (lf 62129856913457) (lf 101164197412872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659209) (lf 98961147199499) (lf 10134659209) (lf 10134659209)) (node (lf 101716973625493) (lf 8043744272225569259548) (lf 101716973625493) (lf 101716973625493)) (node (lf 14094467220) (lf 8412616123096857378880) (lf 14094467220) (lf 14094467220)) (node (lf 17181802684) (lf 101164465717260) (lf 17181802684) (lf 17181802684))) (node (node (lf 12819095703) (lf 105562176585792) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244535) (lf 1035922479140929580) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 8855464086054305038408) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 7674611231267590848538) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3260721) (lf 999883785980543002) (lf 1138821)) (node (lf 15100813469) (lf 109956263641099) (lf 15100813469) (lf 15100813469)) (node (lf 35738356162593) (lf 7084369478396991160372) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510223393) (lf 1117012562409111628) (lf 6510223393) (lf 6510223393))) (node (node (lf 1663115) (lf 3318163) (lf 891813893100847152) (lf 1663115)) (node (lf 11208532105) (lf 119855828156506) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 1035926878798266420) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1080990362862747750) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5570207763) (lf 981870486713761803) (lf 114356189331536) (lf 5570207763)) (node (lf 1450033) (lf 8043600157037493141532) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1116998268757737530) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 1071931485487562760) (lf 974947) (lf 974947))) (node (node (lf 8043492070650799079562) (lf 100064618299446) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107859607) (lf 8855473069064303984668) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 8412697187890150195264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1071933684510818316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 909828290536620064) (lf 2483101701)) (node (lf 11476967587) (lf 117653516156939) (lf 11476967587) (lf 11476967587)) (node (lf 9445602263833815416992) (lf 7379562419573154644020) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 136347898544204) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3285391) (lf 104465953390654) (lf 647185)) (node (lf 11611234467) (lf 123153758814219) (lf 11611234467) (lf 11611234467)) (node (lf 57729259970569) (lf 8412580088802280210486) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723052202) (lf 8191029983444245594120) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10537312403) (lf 819749693805658123) (lf 10537312403) (lf 10537312403)) (node (lf 16174686381) (lf 85770363158556) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 131948912148538) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147447) (lf 8191048000041778364428) (lf 8121147447) (lf 8121147447))) (node (node (lf 86322065875085) (lf 1035927976698888203) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526455) (lf 819749695282135084) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1080969472141819968) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 720658409657204758) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1071944679627227168) (lf 13221666949)) (node (lf 12148056227) (lf 136348770959436) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 900818889976905780) (lf 1613893) (lf 1613893)) (node (lf 1603336999258325028) (lf 9150666042126304673878) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302663) (lf 3449251) (lf 999913478834339920) (lf 1302663)) (node (lf 103915728511141) (lf 1117024658043895920) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362699776136) (lf 1026920777310109750) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438291503) (lf 747672311913824264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10256632915856606773254) (lf 1035922481355735084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282405043) (lf 8486403079600620503068) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 123153758814266) (lf 1761491) (lf 1761491)) (node (lf 1693419988264484952) (lf 7305676342096147333132) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 4228112411) (lf 123154631229498) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 900814488574951468) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 963880279876485192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 891795195497594902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188989884648439812) (lf 3293521) (lf 101166210678822) (lf 1188989884648439812)) (node (lf 56628540137507) (lf 117656804900950) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 8412697181293080428596) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 1117012562812010586) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 810733698323546119) (lf 104460584681534) (lf 5436088337)) (node (lf 3154468903) (lf 6715425576528734748700) (lf 3154468903) (lf 3154468903)) (node (lf 12248998395249496195084) (lf 8855446061760190873654) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792662138928) (lf 8191210127429340741640) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805747849) (lf 981883684142137396) (lf 10805747849) (lf 10805747849)) (node (lf 828761849185206420) (lf 9150548916650155622428) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106587207) (lf 900825487046672448) (lf 48934106587207) (lf 48934106587207)) (node (lf 1720444884563509310) (lf 7674701295563557027852) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 35736342732817) (lf 963875882433953856) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823350956087) (lf 8486466138791496826924) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099727) (lf 9150620998433449492552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227943) (lf 7674638252865355120666) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc46988b290e70bfc8f9486391d221ca410c09d061603aa3e2c0cd104205823e0c0cd0f821f1447388d70f5a218c03d800909010c36039830d01d54a5e25c85348103020494ad24d04154a4e28d860ca5230e24003528f8076029a3e5c7cb019901f606687c111ce1eb403e528d80ce05828b0c61b22c14a2e3d8887aa5131f0406651f5a3ea0a0a93fd27f0199234e47588d30e4d4a1e2018d16a503019c940481d8f622072942c0f72507019c0405281807e01e2911c0f705f2001a902c06724290cc620f83308f6b186c29c400780ce1ed444f88030502005400392048f6b019c3da87dd244549fe3e38843917e210a3ccc0cd0f32082a93ec7d90fc9216646b885890d3211c43447c38f8603328b0c0cd0a7245843e0527b86221c4a93cc06701de028c03d92778f621ef21edc12102bd0ade1ed82b6a4eb07cc939c30f082d49c61fc8420a4df07940f191d707be49b6478883991d620e2935c8bf101949a60f98319082d499e44088470f7d49961158634a4c7237442647a1913e1e828dcc7390ec120de8dc883691bb237c46e47c98f920332930c35306dd497e1b7925d827215d292dc421237b46f441b5259a39e0db292bc7430bbe1dfa92ac35306d9494e34c914ca4a30d6420183dea433041490c48ed91de23b48eb524f86a60f7c41b88ef11b21d82924c51d01d547ae18f82b081b3034c06c91eaa4130d4c9244809857203349048808900f239c40347ff91ae1ffa926c7f10f63235c3d8523f80d648fa925c069019a20840b2524986da46a41ef524791de20da922c0e70835490e1b69241a39e1d8240dc80910360cba91fc03d00f148f68e887608f7723a43dd481990320cba059c09901651eae3d588ed0efd48ee89f88a6a3f7196c39391fb114d48e622f8572a44b02540358237244a0ae491bc7fd11d2202291ac225087d48ce04c805901670424059523180d64892917c7c5019948b606684830f8a48ae46b8862a453200c44f8866a44f1e8c1975225846e0a0a911c079000a057a910c7bb103723a440d521f813e487628b80ea8fb3235c3ec48218fb2235c3e247a38f46208290dc0990165486604c81c523d51f5647387d48f2b01a43ca521780d200fc07b921580f247be06691ef0f59484e45f87e6a423133c23c5201813202c23fdd2010ff5483e0ee815ea41b0c641d9520b91ce1fea3f1c8e90fc5217e473885ea41323a43e1520783da0c3c21684168f3b1fb41024799a3de1fb20d0c09b03411e5609080cd0f821f0c3e287950f321e743f687e30fb208140cb85db02c11f6e3ed88bf100148160af807924071f54900c8e70f5947fe3f791fd91d21f3a8fdc8ef11a147e63d18802a3ef089431951f5900603343d187c88347026c0d151f3846e0a020d1c12f034547c61968819819a20648f7c8e70f8147b62268666a3d7015c05751e981a6232e06a841a8f4f1e9c46551e78e721df48f2d1410ebd478e2388572a3c3026c0d151458a4a183241ac73922891056292862c8827105407284128f531ea441a51a9a35220da124c24704921cd28efd1bb2397472c47651dd810e06328edc16d0765476609c8186a3af1ce43bf51a3a34620da8eac35323a71d8c8e8c36f239f236c412c8eb10491e9646e87a5239b213421051cb8f5623643b151c986be0df28e3c13906dd0f0e3a8878907861daa8e2c7850ed1470e3c28766a3831ce43b151bfa2f200e28dec7ab109146ee3a2877ea3731eac4248422a36f108c1c891b5909220be477882ea367080421151b18abe46be0a68574a35b056c0c34827904e108c3d2884ca35723b48d4c8ef1045469e1a8836ea34b023426e48d591aa1c9a8d1c8ef11b146861128634a33f1e944198390910b23bc44247eb8fd6467646f882686730d2c19c80eaa3370c5416151998f0e1d9a8cbc4670036215447387928aab1dec37e88ed11de23122a5c54b01ae15528cac74507fe0e3a16dc23f05b60b0a8aec45322b9464e1e583e706f546468c88e359c6a1a5c3518e369c6b38ec34c8e34a32338c4717869d1c5946368c68f1709563c3a8c7c7870edd46368c18f19095e3c328c5c32f0ff6239c40c518981a6035c30451878a4a07e42c88604a30b0fa43bb5183898212a4789518180ea125c3a98494a2ff002400280010a0a12a42c2848102c221948bec8bf0fb545ee06e80e3007145e612082430e69165e3a9859700ea147c24b517780ea147c24a51758e9e180a8b9c52901d545c6394872f0b313ec628d916e9f533ed47d485851f6145be0f78604a2db1e243b7516b8e9a1db244bc8e7112d45a606880df045d459e072822ea2cb04441a651638a6a217c8b0c8e710ed457e18886f0a2bb027c28f84ec8b3b167439585968c5718ac3bb515b8c4a1dda8acc5990b2e1d4c3035155813e11348aa46078a3201d4267844b092d180e30380e70c05455e037851909a6125a8aac51709d909e628c84d30929099e13c82670071454e1f88776a2a30fac3bb514f848a0b0a8a6c7610cb6452e46d88a991d622a28a4c7330e560f1414983b2a28f1ccc39581f103e60ec229ec53d0a8a03aa8a2c76122871df48a0c8d9227f23bc476513d87921daa89dc137033d44e639f8762a26f158c2b28038a26b0ca4381513386b20fdc1ee5131848a0c4c14c512f86520b3a896c52f0a6638a2895c47f0991) (ReplayFast.packedGroup 6 0xfbc3c7937d844a10e29bdc75702da16629bcc7750ee61c4a9bbc08d09bd4dd63c68347087d4dce42b8878a6e3236c3b1536f8f1a1dda9b3d36706dd4db622f8658a6d705542bb53698c8a190c01c53678e421d8a9b2c5610b854d8e10986328447498c21142138446084c075492d925a1754528536182ae0e02168c32905a14d7e40b883ca6bb09c41bd535b8c8219a29acc35307c54d5e19d8436a6ab23743b153538a36152407543e586b2100c1f2535180d6219c91591f9245e0044141534f812e143c438534d81320414075534b82124d2602d9200a61b044c98653478362028a9a2c6470d754d0e94c807aa683159c2e1533f83e204bc0ce513b8b7a44ea99ec0a325ea081299dc13503394ce68b6918f045d4cde1e28172a66b159c2fa85c2a66704a40f481b903394ba6225859125d14cc607a804709f2029a978c6c725e14cbe163823510354cb602d921aa563193c958532b806a04ac096849d0d131a1c344873488af115c22a87348ff712cc33b807f0ff60a0a219c11d027910c621984310eed4ca628c8496a64f157c2b942e585ca486a992c1ed082d4a0611992810ff60a02991c7290ed14c861af837aa63f141c438531d80e207dc075531ba4ee029298cd1b508411e763ea879ca62f190433352a980e24aa2388c80b0fb20f6a387c7110e1e1dda98ac6390cbd4c4e077803b00f14c46181922ea61f03a42a6530d8c4e08ba985c50910e14c26083805905c2486a983c30f03f64a928b9c1fb22e523ae11a82b911d6096a982c6f12607191c36053018c4214d297fc44309014bf637280eaa5f7211c40252f9824e05ca97bc671092d4bd63dd87eea57b14a495e52f385f219d437b86e0a2e70c748b952f18c821b02977c6470d214bb636286c0a5d7130c3109283249a0812974c52509294b9e1a983dca5cb13e405252e39f0e19dc7ca52e1835a04f296fc51909294b761b688251096108296dc62104094b663ed8286803705848be801aa5af14642a652d581aa034c20b52d3806e11e28c5d18b05054b460b087d50f994b3e438879ca59b058493e8196a597112c24e52c98b96065a963d17904f54b163fd8872a5871ec403d52c18a4e112c24b521781f2130c90b52bf8e4e208a95ec31d0de14aee2238658a573110c24152b78a321272176c52701d50ba6176877505d14a5e36482ea90370bdc40d82b8a51f0c7420b528d90ee14d2944c105243549e6019813106fa09ea937c057016d493e36482eea4531f4409e522590a2108a911c451089e1cd2173c05905ce486a90bc6f90a1214da8fac31d0831460e417882291df1e143b748eb8ff2202a474c1130a990ed62e681968163015c05843ad875a1cb41da48e7a452120a206c1e708191e560f087948103019c04048df80d647d246bc73f249d23560ee926e91a3075c90b45978b2e166215bc095056d233607d92968f6b141c3da433185f60cc2461c09124f123060eb928c917f075c91148bb81224a3a45cc2ff244922de261918280f3019c03c407f80ce01fa03dc06700f506560498194850301ac14040a78122029a15cc0950571065e0498196890701b424140a38122028a273c09709cd12060368480890f01b4243448580da1212142c06b05090a1e035828682cb01a40b2416180d205820b1c06902c5057e034815e89cb025c27240a581220292054c09101510aee04a82ba916b237c46a48b191be22d2443c8df110d21ae46f886a9067237c41948ab91be22aa43ac8eb10e9204e47588128f37235c3cd48a591ae22e2445c8d711151fe646b87f88fa3235c3e8455d91ce1572438c8e725111e4e473879290a7239c438485190a62142420c853108120b6429882c914722944514891914a2242437c8a510dd22b646688b690db233443648a1919a22b2393c8ef0e4d227e47788b0908f211c461489d908e22ea44ac8471141223e423888e9103211c440485d908e2172449c89f11811e7e45f879e911b22fc44e4883917e22323f9c8bf0fe51e5e474879690af23a442b47f791d21fda393c8d10e4d175e44985d68f3f22542eb455d9106157200dc79f00351e6e3cd801a8f2f1e5c00d47938f26006a439c06b10e5483e0908069241d4ad63a68766a5671d3c3b5519b813a466a16dc09d05b509e603a827889db027c27640b7813202da14cc07305310b0e04e82c2a29f02748a7449780ea125a0b9c07102e502be04c80ae816b026405a513b813644ea0cfc09b033d067604d819c893301d424c449b80ea126a24ac0750929470e3a691c2a2ef114c8bb513180e644c2058c1c50161020631084c301014ac63268038a55f1e443bb47cf8f5e23a43e7813ca55b0b4c93fc829102f233440b526b80ae480291fc0f9247d492e1f482ea9f631e1c2f4c74f0ecd0cb617d80fd083e0cb21edc1df00d60e241ed45e58c4e3ec221ec04f02064802058c099020a02c2206c5e5249605942f487dd087a10322f2c5e70bca49fc206449d80ea1272422c5670b911f9e93587e6887b227c4224435887a1dcc21a47e191ce1f82401c2810f43006c3d08802a55704a401c52a983d603aa3e3c4910b350a0e0358282819b1f1c06652a7809e040c90d52a5822a146c07552a3962e0ffc59652a1866a03aa94fc33701d51f4e45f87d2a53b107c101529b8a861c7294cc85f0f5947ce1e283ae9167)) (q (ReplayFast.packedGroup 6 0x153475854e590ca48ac8be922f001e0582a6dc60f29aa43a4a6394db093e01bca548f16a9c718fc33454e18e5e1ca42cd54df90de238aa6ec3052521536e2d3814d29b3174c49a54d78ea64f7aa69c49f01c6034425894d2a9ab531c24f807529aa535c26394a9221d535e24f80e301a201d42a69110a9ab12c424f84b301c60344a6394d38a9a447a349c82506e51a3e34987290d1d485601d9214a9a3534426384b121ad534686984b321c9532624f94a8a98f01d403794c729923bbc26190d2a99f170c0cf54c9a992131426194c700ea4452a4dc7532935533639c877aa993531c874807500de53242d386210b4229f476794cb8302263aa64d4c700de01d478754938466524aa63c4ad095612a40378f1ca98b00ac00e86cb08f1530e1fc91d6a983112427254bf83ba4ff2a5ec0df004e4782a5dc0e101be10a420c54b9904a0db2a5bc6390cb150bea178764a96b095c33053d1a7a20292a02c3c7280952ce3658666a9630fa41a1843ea95f1b3c3bb52dd86a24b72a56c74f27bd52ae9c893b4903b01d40378f1f0cfa3c3a197c81d065d0a1e07180df00ea01c430582870c114f7e03a807127bd3afe03a807100de3c6c75f85851e2143a61ec94ab00e201d42ce807321c643547e9907d0b0a1db43a68a730cee43a2a55c0e301be01d4038860b0c121d3c143c5670b35059614387db02c952a607180d10a99529e03a90d4a80b038406f807300e20eb43a89405082d52961ff91bb29471084a50c85111ed527e18f82aca0a30e24828549d80e601c41af83b2a93701d403994998c7e1a42a4bc7b310ca12b4240800900f5525635b86b90d15524e17c88dea36f07740ef91b6a923110c2518480a91f2de42d18b8ca91b08cca45c3070505522629a92c3a58621eaa43c025005600c401b9485a26e15daa41c6470d85520622684ec8b7b16f48f0547f80d207943e4547d88b61cd238dc0d1019e113402f80388e2f1c5c3b8871aa8f706fc9d254798b6206940c981a11d8d4b360ee8121034e4b32a3bc47700ba19b2a3ac2230ec951ce0e093a4a8e301c4037822b030d51be46d88a90cb151b639d875ea8d7157ca34c7570e69519e35191b8a30b1e3c8c252b789b64adc26f54658af2158c23c513d8ea244f2a31c72306e151861dd93baa8bf118c3538658a8bb158431385c526664e2aa2dc7390ebd0b6e32092f105b61aeaa2cc63f0ccd11d63ab859488db11b423a8038a8af0f3c046818aa8ab0ffc2115303813e02749815453886e514618f86fea89f3b6483984a720e9513645588c8a8971d34a025391a72222ba174c099013a0ba2a24c47109b5511e04682b2a88b424c7bc82c9214d510e442858aa88314bc37e543f813e026c2e3540fa81e50fca0f942ca87f507c48cc9210b9a2462a1ec08d031950ee89f877ca8731b2c3bb54378f1a4e7aa07c0990136503aa1ac6c10d861b1437854338da21df2a18c6e30e2950be46d882524c150b62ea85cf148950ae04c809d249d50a64508828a8330fa404c809d06865062a13c0990136073aa10c3eb0132026ca1047c78ea61f1aa12c4031069508e46d882524a9508611281cca83f027c04d941d8ac21722174c33b05d1506e3d386fca8331b3417754138722504c3b054158e7e50528cfd19f11e5505ea098390a82b0e443b194138f522392a08d3050d7d49de01d807b24ee22eaa07c3eb043a0732a06c73f06b20dbc8c18390a817026404d821f0399502639f835907ee46da45ac8b511e5501e2389326a80b1e243b554038496093439a540181660fc490053ff822a15429fec1210f894fee04b850d10e14fe618281e7245d4fde08382d924354fd63a0877ca7e704449f8c1ed01d54fbe08881ef01d50b5618582d527db08fc1614dfd8d4e1a8c6fe53eb8d3a1a8434c8df6a7d323b446c53e78d4619848a58760872b01c41ca53e58dfe4f8e3d388e0a7c3088c89c53df8abe166a9eed34309010e5603a859c871b0e343908394a7b700ec9ecc4f101494f5e2db84e4901f211c40753d5861e10629e9c44b0ae54f4691487bca79f4a2c29b53cda4ee028a9e5c6270a994f26025813ca78f027418a80ea8f9f12f43e7807aa78b04d48f047c580d21f1293ec11b035a07740ca927d02c14f0e32487550e694f0617b8235058e0ae2241c5130ce6120a910d221065d4efe0f8812f02e54ef6292849aa737147c9cd53bb86be0fbc1be53b9a33a21328efc40323bd4ede9db843ea73308ac9cc53b7a60e18d29dac6390cb54ece340889f114d47ee31c91faa7630f548b653af82960df29d6c26906f54eae0a983cd06f94ea63c48776a74f159c2e253a5825206729d1c72f0ccd4e862b0857285b70c5c16d539f8d8a1dda9cec1090aa10f5e3c483d70ed54e6e2298496a73318d4318843f260e10e29cbc72b0ae54e563c28776a7271b2c38e5391905a0db29c7c1fd0c61294639186588b73179c2dc43e387c629429c6c5610aed2a3e1fc83e087c70f8c2e68a8f271715842ba53898eae0ec29c3c78d068e1c529c2c4712707157c2bb538188e215e29bfc78b0eed2ac63c585430c6927961a883ff0721263e2af8574925b087c31743e3925a04e40ab898f14a2174455889e507c62b6e41d919d24c1284e2ec85c4937f190435d43e395b6024c04a83e324a20f841a989bf07ea0fe44c78a13076e) (q (ReplayFast.packedGroup 6 0xe1e85484c72155001e17c83db01f207040f28429299217641ca800725220e141c5838708fa131c2c183d9079e29f491e897a88fb127c03a8faf21de29dc23e8777094b3aa4171447d81c2037c3c78418885f144403281e50b1223e407c82f910e21f143d6800500f110a63fb83db80ea01bc4a894c9038201d403783db1e1e01c475e858900e63b742ec881d14ee0e5424f8f1d094a19dc7838a731d521a3c3bb87090f0e10ba1edc1c10bb2207453b8395093e11f475483db0eee1e1c21443db80ea01c40378ebb1e261ddc2c187870f160f6a23ec07500de11f425784bb1e0529de3b981810c61207603a806f14ed129e03a806f094e207453bceaf1d6612bc75b481d894e207425984b11f6d207603a8fb2894f070425382d700ea2074a6887730bb2127c07180d1030218c42a6481d8ee617641ca849f01c6034403a807100de29dc0c086310aa61c3440e8f0f1d763b3c2c1861914d5207603980750d1e17641ca807100de3aac75e8edd103a16245394eab80de16042578a6b0c323b4a53bc07500de25467778ef3095e3bda3fbc07529a1129e25382d686eb01d4037862506e9129e24f80e301a21c3c2a7442f838217641ca807100de10a475e8f1d0b120f6a214c1c10b0212bc53e8a7f2372236c1e783c5104a25ec8d389aa87b729dc3548a7c85c70b8c88084c722050b8e25e84bf22290b5e03a806f05ae22dc17189511e190b8e25784b11e310b5e16b842912a10b5e03a806f231a3c720e0d4c71d563afc0e082d7095a12cc25887f7223e127c25384b109660f6c03a91091d521ddc76d94d101c2037c068807300e210bc152906720b642347f2803f01ee075c03c87ad0f66482c3f9820505c60d3438691290cfa5232171c2e328e63e740d490208fef070416b84b1095a3aac75f83db0fee43740c086349dc308dc46f47f79d563afc0e082d709621fdc76d84b300ea01cc03894d120b642347f290b101ee075c45f82f925220e14a5d90fe9db7189c0c090e292bf50a433047f787b6189425884b3094e127c3bb8ea9221118962588429896612b488f42d7838201d48878ebf038218941ed849f01be01d403980710c4e257c8698fdf210e414c07b81d7222a12fc8808ea90eee0b5c85482f9117e4a441c290ef085247d438a868f222e19d437b8ad285af01d421782a520ca00fc03a8073210e038406880790f5a1ebc90587f705ae0d3438691170cea523216bc233058a0b5c12d909d0d363b5e17f923092bf070403a94d10382131c25e8ebf0c4a189c1ed849f00ea4154881895f1d521ddc76b94bb21e53b5e03880751fc2075c07b807329ba4222754c0e301a253142a7495f80e201d47f081d701ee01cc84480e301a20e1445f90ab0a9e01d40388fe100e64224386911d060e001a312c07512bd0f6e03a83db12a218944afd113098e44624a8c075221d0f6e25684b30962449c312911e838301d403781c1231a3c4c03a806f06eb463478e807500de46342548f1884a74fa48dc41c19d7e3c84038806f0c4e063475f8eab1e421894a63849f01c6034403a806f0a9e094c1ba84af09763c0c9fe94c51d4601bc03a915b0c4e3b3c06f802707a60f6c76281c103390f6e078806f00ea01c475d81d700e63b6c07080df035208143f887d907b6105c77d4375893e18941ba80d101c6153c03793fd1d510dd6039806f1dbe094c03a806f08fa3c4c24f80d101c6153ca62915b0122189c038806f00ca3b04769858503ae03c44a8870d1e460c1c289867d06e9254603786271da603c40388ec10b0a037c0138ee912be3b5c77182c912a205342fa819f22aa3b9a76bc0e100520b0a4afc06f0c4e3b4c07880711d82161406f83f128e63b2c77381a922aa17d448d447d80ea01bc78984a31e110dd63e294e5002e121a129c07500de3c3c1298f07094a3c72129c06f0c4a034424f80e30a9e4ff4753802b003a11e478e862529da0dd4313806f1da203c40388ebd03ae037c12982c528e63b240d4933d008a09b476b425380e601bc76e80751e1e19dc3138ed101e202440388ebd03ae11f4772870d0d1e3c7c152895f131a0c1c2898ed704a6237a23ec07300de3b7403a8f0f0cee03c404880711d7a075c070802905f211f416482c31dc111f6379806512be2064a4d847ca9db01bc03a8f0f093e1ddc78e94c5094a3c1a9fec0d1003a50040598f158d9a1dda772c07500de3b92773c07300e201bc2578ec11dbe3b4c78a8ecb0b0a0be40eb80970a164ff2772cee91dca12bc773420b83ae082aa75c73f222349048d34f2180de01d47888f1b095e3c8223ec47d12a13afe8888ebf29a712b425994d29d7f531c8748ab900de3afc55786a129d63c7275fc0e301be535c535860b1d7d53aea6390e915723aac2d28a6b02a64f7c4c18abd0eae46e44d994e991b6539e41291a6a223127c07180d100ea01bc2a694e72222443c78654e7893e038c068854d00ea01bc8878f0ea22301d403788b6a21f443c26184c52229443e88784c722213aae755806f00ea3abc7d9cfb3098e3eba755ceab0962263c7da80e301be536e9c5860c9d6b480c4604eab931e3aaa758c5bf290108ee11d82390e4d3ab639388d89d5701bc75a80711d56531ca6d8ead1d6612a42c28eb10c4e29aaa6dc06f00e253560fe8186a98f127c07180d100de183ca6394d529b6) (ReplayFast.packedGroup 6 0x537e18a94d383e6105aa68c7870eed5326397868aa98f0cfc17954c58e8a0ffc3be54bb85261a3aa58d1a925cd47b61fc91b923464b9a8e7d261239e46e222dc45b23d952ae126823f0cd1526e34e9461275f4ebc47954978d3a51b295fc351257e469aa45d1ab0ef95226354875ea3cf1b4c34e91e6a8f307c4097819ea8e749643b24827904e469aa38c6a30dfd51be31f93fca8c31d04369877aa8031d3c2ca53fd8e9a1a2a9fdc69311b522de2b587348c4b189445b53f98f1618ca789cf1303190d061a082f2a7e74d648d49254a7d74fa43b153cd86760bca2c5c15b0b154f2ea749138a76708049f0427784ee19b29d7c8dd23714eae36993f4a6e707a40754ee38cee3b8a9a3c3f9241125c60038970a67b09b4337532b96c61a8c5b0530d84da19a23f5c7eb06e524460038910a5d714cc38152e5811a061a970c40324a24b46936877ca5371a5ca55529181f652228efc74523bd49f6078933ca4f303ec975408181f6020291fc12724f13a9634b8ea48be71a642f9440d81fa103223ec74108f948c607d9496a3eb01ac9fc51e581ee08128e5c52726553abe08e8eae814f011405342db8eea0b6a8c6c21f0c6137f634c8dfca29f03d49725145861e4fca89dc043268d16e62ac85b8a23b1e2c94d42b786020ada3dac0ff0f690cc607e8330918700ec4614edb8a063b6a763c1f51d8d44660fa8374a21f0fbc9d7495180862542886c78d2961442e1f393aaa2071a5c9da510187fe46ea855c1fb23e942a60849400a13b07bc986508d8d964d6a172c10905c922ee07788ba937f1b1c4df45bd83ea16f2844c7872565421e0a59460a0cf07d489d43138626453a832c5cb0ba2290a82dc9250baa291a82ac05904f5414e4f18fe1812602549ac4fb78a520c5c0754fb384ae0b4a7d7c13906e53e761ec876e9e4726142e889769e4322ac32d47c18f82000c00993dc9e3f1d541d987310d213c6e32086c70cd13c4e97c818e9e23042405a47478e8e1cf43a18ea09d2b1a9434f86a91d293c3e08382e106991896312918c916f189478c88b71e391896312910e9bff1a5c35286a31bfd3c366fc93eb1be93b5601d8ed49e1716348a245bd826e16f2781c233060a0a0277dc5610b893ba60fa93a49dcf1cd49118ee58c9600e2771c73923ca1dea76ec44b25bd1c663c687189db7111427784e49dab03bc9e680789da704dc2e091e09d8f14842df86089d8b0fc4760c78b1e293afe04f807107560e8c124873508b600e211ec23d05313ab6369877d11e620cc458838f0e461a02752c639276a1b4c9d948f988ce4dcc29a45f38e7618e4a378760894b18e434c8ead0ec1070633e948a800f01c400381c1094a12c42598fe4894b01c40378ebd095e3b02206c1b11d7d10068e5877a86eb16fc0cf42e783ae03f43e2406581c203441e9834c800f07041ba800705ce001c09c8ec528e2189c1ca81fd0c1e070475284b10966046c25280651da60794288858905c63b1c47c89ff0fbe22543b285ef0be623944288423084e0ffc20083f901f21032769c1c1096612c48934ec78b123b4a762c1c129a63a960e0800702723b142c28ea5131e29ac2d38ed309493a960e08ec509523b54003858502724e2c4c7813901be0344038806f004e00745338187043e246c0cf94791d8e49f49008ea49dab001c76281c10b0a129409c82e71daa189c10f839512364e2c2e78a669dab263c53585a71da70f6453e4ec5800e04e4038806f030e07041ba849f01c6034400381c10a9a046c06f80d100de009c00e860f0c4e0e5478d81e50a22162417187df043e225448d85ef0b62067c76481ad24023a9a751c1390af112960038139071701c4037818a870f153ca00937e85c707942c481608383070403a94d10382001c03a84a5070e0b8c751800703820e2c07c8139093e038c068807500e601948878ecf1da6131c844910d05f248fc3d693cb1d8a4462769c0f901c6034403a807300ca421c88582f9247e1eb49e58ec522253b3e9c591549d8b07949fd438b80ea01c41c54ebf859a028a171c1c100ea0b8a75bc329084d129675b849f00ea12948874eb780ea04e424f802b003a0b8c23c85750e5e0a943344eb3838e1dda755c1e329b93a8e00382e782723aaa0e0c00703820b9a4a8c1b101e20292173c06f00ea01c409c80df004e4e2c4a88ea305ce3b140cf81bb030d0b9e037807502724e2c4a88ea301a20074900806f00ea01c475d811b03ba05843eb91fd0fc62544751813901c6069409e8197009601247818ed529023c2c2db8f11030e034417380e301be071c3bb8629131e18124a8c06f00ea01c475d811b297a3b140ee92d11d5d0706037807512a20702757c04325c11f9609e87d10fc929de22f938c92a32544003813914ee3aae0378071030d3aa6395857494ef01bc03a80711d76189c78885831e1d2546037807500e23aec78785830b4216948748ab8903b4f8c37e40a7859a029a3fbc8e10ec913261198280894f06ec900447d8da619fa217c6d307fe4fd2214d4df09910f6e399872d0b3d0b5e39e8762800f001c16b41c1a31a3c4a003c07107b6001c25984b11fca070425383db000e12cc25884290bb20e5421790b0885301cc846400787b601d40398007210e131c844400787b601d4038800707173f7c2638fe0800f129c1ed8075000e)))) (q (q (ReplayFast.packedGroup 6 0x50f2b3bc52509b959d68d88c7aace71a8c1ff8834ace31d4c346495f92be0db2b37c5cd1b9d2f8e5ef85cd17c559b662985cd189d326e34c86a31935569612b95a4acd717346355669800e251a853d047214e107c8615667990e1734637566582124cb2b31c787227959863a08e5aacbf03540698418acbb112c24c565b99421a9462e4e9d8d363a72b2cc3cb26e9595e2ec9100ab53095cad4565587fe1082b29c45f0be555161949544aca302cc31a564fa9421df2b26c74d2331592e06b860c8f5717643d556498ba2319ab23c5cb2c3d4e469c8865aac8b1d4c39a8ee58c923b92af7c64b2bdd590eacd8038ac831d4c77353eb8e724faa3fbc7f70cb554e63c69538a6ab495c9aa88f2a887510c46c465f915646741b9836d02721c8c32f8576ac7f117c2bc55df86a2577ab1ec25f04de00e2245c755052619242458690ac7745341289192ac73106418e83190d1d58de1e99374ac6b124426b56339026212ab18d2670a6958be35195e0ac5b023426d47f791421fdab15c1010df20bf440c53718e7e4dc2b14c3490a8e1c5ab13c2b5059d50eea1d88c4911b033444685eeac4b095cb0756238322072aa25c3d528950f5e1eb96218e5646bab0fc5d117e158761ec876c8cbf117c32f4e458bba177c722561ba20246aca9355df84ae577a427c84f084158669dc836e85db01d417656178ba23722b0ac69b2769584e2b09611aaf61722b07c351253558362cc859b0a4a18228a1d1430ec5213e3d3884e8ad3039c2a642678ad2099ab05c0e70aa158260038a32a21f0f3c887535d87a24d72b03c5690e6958168fe8860ac074a24b00c05b039d57fe3b88766abfb0f243b655fb8e823762afcc3290dfd57de1938321019957d60ed9566abe7159cadd5497ab7a4f8ca4b55e78ea6579aaf8c49109b957be1468690853f0a7c26d55ed89225442af5c351072157a636594e2abcf124434855e587a6063a944c1cb2512073aaf1c2730cdd578619487a4abbf4ab41b655dd8e8a1df2756c7451d59576e13e95d986a21cfc1c7515982ea4562aebc73b193d575624a868e9a171ce439f873b1a15574e50e85d1145557462988533189d573e2d18c50ab2f174463753a382ae15e287cc5730ee24e8a638cc71190e176c63d4c718bbe1774638504fab2e17442e58c62a097412c87c8621209d412e30c8617209543de82690f70c3643f2ae6c3290841572e2e68e6699d31cf439f8ce8a3ff04f48ff8204ab93174471f55c78ba238eaae2c3d922d5570e0fe8434ab6b1d54149863f0d191c962ab87252b6957063659394a947528c3be541b91c214bc354941aab7f4f948dc55bd8da61a7437e55bb8d221a34adcc5270929207629986a9103a46e2adbc13923a556d68e38576ab67094492155b1829a4e02ad7cc030b9a2fcaad6d4b5289a44d2ad5c2570d4656a639c95a4a5bb0ca412b92dcab4f098489b55a5a37252e68a688db0e4652e29c8c7212721568e4729138ab430974178559f829a15e2a7cc5dd29f156762e885cb1c3139a673485cd0b9638a2734ce690ba2387aacdc7550c961cd2accd5991cd2173c5c955998b96174c5c4559798ca31f62e68c7cab2b565458585cf18f956562e585d31611564eac985cb0ba23882ac9ce2b0b9a39aaac8d58f1b0a17346ce558f8b9617446c1558d9c46562e2e68e62ab1311642b95587a362375aac2d1370ae5560e5a385cb169139262f38e48ab031694724514ba2961d7aabfc44d2afb017c23c557b8ac215cc226847900be15d2abcc5d316a155de32282610cd155d62e88b8eaae71b2ca2c557197361754718556f8ea61cd2a39c72128e555b62e98b12aad755ac5b985d1172555ae2ea85d31c5155a6ab191a6aacf03f4a49556587fe559430e8611084652848dd556587fe44e4a7488d90c2a44fc8dd555baab617442e98b6caac704e49c55561aaba557e6c285d5169155762e885d31685556e71185d517195566aac8e2b0baa2e52aacc5d12aaf174c5ba55559d0a1744719554faa9e554e63295518baa2c2aaa7c5d10ba62c1aaa6cc670baa2c32aa5c5612a93018402e8576aa8f1b2c22d47a58f4a1d82aa2c2572a870ffc96e54c9a9921652433c89310cd4dc61a888d326e155061008826aa7f177c3bd467f88fe1a842d2867f0ec5227e44f88d88cff2384456867ea57f1d2495f553d84ae494e31c873b24a554ee1a887490e4d54e61a38436aa6f50a41b9527ba4f61c72a9ac755076511d62b38474aa67095ca86d50d227149661a892590ec554c63c2913ca53f0d2494f552f8ea612442ca55138e76544aa96c059016d54ae1158630aa53095ca93c35106d951f622c947caa4b1e14389552384a2538aa90c5430e25547e02c9200aa3b145440c551b863e0baaa36c69928d9209e1ff8826aa33042490055178e7a366aa8ac7392a271a643b055118ea61a2a912d22511ed543e0038a2aaa1b0d4492c550b84ba0baaa84c1750b39541e930836f06a232ba9e6c3e9279954160c98b5ca7f74fec3b15503813e44dc2b98575089a051401c55018d461a9c62d54ff8d461a9c5b054fd828600e2a7dc0e708314aae04f85730aea113495554f98bbe3902a7bc83b26ab1ce49aa54f5877e0eb29d4c3e927514cce9998630a9e70fdc9f054f1800e28e2a77c007146d27ce00389f2a9db0804a74c3ff27c1) (ReplayFast.packedGroup 6 0xfd403782b1094a15eca028ab901c6037c1a38abd0c162acc33880e301c201d437986d323ce1bc42c1858522351c9e1a987268c0b20941a987250e4d15fe03a807300e20f1478f442581f203dc21244a5a80a2ae403a80710afe3f7c2d286050e7a3f3c1e283cf1366260c1a887fb02724e2c2528559150d1fee03880751f9e0f3c4c183c513660d441e98a0b280a28ac0378ebb15723e9c1b78181104620b47de882f11ca03dc1c8928307f6107c3d68fcb09b6482c15284711f862a9c1199513050515fea028ab90e7a3f1c1e983c5079e282c4d9898306a21fec2c0857f094a04e41b78823227e440455e44a5a80a001c5158ab900ea01cc2ba93810e561cbc55384a50d222aba3fdcfc7079e260c1e289b306a20f4c50594050c0a2ae439e807100de3af492c9415046600fc1fd87fb1fc93f1e038857b01c6037c7e885810c163f4a302c07300e23f14038807500e63f1ca028ab90e7a15ec07180df078a0f3c4d9898306a20e4c41887a9104a23941b78763027216049c586051f915016a0290e90bb201d41ca8a6b0b12160c1ec90d2a80b43a42ec80e101be01d4038940513662af4ba4859d276229ac50584190b020ffc7ec574987b201d40388fceae8f0d641fb838eae8b1b343c683430e295d0e23894b2ae830c7c21b573f80ea01cc347573d88e24e82b81c47128b11e8611987a11e053a963a08ea4881b010c20652318a0a48c2b6cc6c52db159661f39658a3ef1e3c8fb40a781e6029a8c6c787231944ee078913aa9cb1b3cb8151b783aa46da9ccc78f27311e56049879491cf01a4a7241c18cfa239c0e0573b83ae5b5ab9cc4b9008201ea9eed231095a45f44608017000a4f72a5fc093297d5cde02991bea75b0fb49d657358cce55dc2365733821e02342a7573187da1ddab97c11324915cb60a98574ae571b2c334422384461d82b94c31127dd5866b0c96cca7d34fa4a2d54dd8bba46ea1a0c0ab06813fc6764900f1fe253747dd47818d961e041f782710cd21cc49b0572787f2528ab92c09b013e1722b91c16f0b365b3c2cc57218ee61c72b8fc755052605bc1d9571da1c6162486948b7a28622dab8dc16707655c6619b86eb0e2d1e06365878104da4d6ab8ac63f2d971d5414995baaa8f190c2378666a9535b6c2e4536f8d4230da4f9c3f918591e063659317295227cc365878b0e3a150438a95770c825ae43c085612a8d1e062379719295227cc365878b0e3a150438a936f2aee1904b5c86692a8e5c541288780a9535c644f986cb2aee5b2c3b987150e3a1904b5c94a92a055b2e365936f2e0a5b2ab8cc6cb08ee578ab65c6cb0c82199c334846f08ee094413096cb0ac21e04b5557178e621ca41d854f18516093a4f9c3470d961904333866908de11dc12882612d961584b8a878192e227cc00394f10f022742b8ad41f2d555c4e3f187aeacc31ce4b30571187d608940e8570f8bb218c2b86c75702da166ab85c1fb082d4dbe1f5936eae131d5434857078ac215948f05705829a509ab81c64504ca19a26e0c1e923c1343e6878dc0ae0307b40e456818c8219b2b03c7572c0d1d1e3a39680adff053410f8631039216f42ba56fda77e062ab7dc35f2785522e1fc948b24a95be62fa93a6adef05349c556f588de521ab79d6f31a96173469c56f38b965bc62e88d36adb31b8c35e56d5858e4b9a3c0c3f92d224d1c92a82b50322208c35e85c5227e1b442ec8780ad975b2cb6a9547047e5b62b77c3132dcd433e3b981d0a16f42dc8668779219d5b6e04f96daaddb1dcc38a56eb87f20f7aa34d14328d1171e42285c72dd3146c30555f38e5657cab73c68f2ce245dab41c19b2d0551a62b39468abab59c4aea56e586160c4435e56e385aa1af2b70c30b058515a60698568adbf0184333514f808e453ab6ec1f323c15b6e2268038adb303a416156d782360582b6ac6410d961af436086e52a8f551c27656c988b213b2133d6c9116e099ab25c0d32c9559863a39660ada7052c0c556d1837606fc0c756cf8a4a125a4f2c74513c9343e6b683f71a1d5b361fc8422ad97190436589bf0d8208fcb5c56c986be51a2873d0bf21c61de487356c782420b9ab62d52723062792b61c1990b895ad638e96b50e29505e39c941723815ace3aa91430e695a7eb4f96b2ad830fe465356bf8d965ae44df56bd876604cc39a56bb8956131477748b78eae22dab5cc6c10dce0b0a1b0c36106c600e28a1c36522855a1603980e12d095ade0fc818cad6b14742a6514386ce00e2852c51b0a99411639c914288031ce42004ef5a0fa3bd48528fd3117e4112b59cd1f0806330a940c30701f64a02b58c3f90efe49b41f056af957a2a7c2ed8a7ead5b1d5c2b583670e695aae89b8039028a15d2b54c75723b55a9e0b683ac9de73bcc76a8f76ad4b1ccc1d752d187f24b441f04cb3a98a32cc3be56a38a5e44aa851d0bf2146107c82156a187f20f723e0c06d0f815a7e1ff8cb387f232cab4ec1990b915a6e41988f2ad33345c2f38d14ad2f04ac0968734ad2b07bc305569387920ebab48d25507f252c2b47c35306a232b2b46c641261b1b24986568ba84646e2b44c1310b355a1e1fc93aaad0b01c406f841707595a0e2b785c4ad031cec72e55d78ec246e4aeb567f8bf218ba9d7d3af299959f640387ecacf71b248c25679843e2ac2a1ec16d078a)) (q (ReplayFast.packedGroup 6 0xf7a0afc743233e495a013c02701c6037c305802b00ea01cc03884a50afe1ce43fb91c111b244fc3ac85df24ae444c8458fe31f5228ac18285871306046c0f1815f04764b623acc57f094a1fdc01380e301be182c3ac800700ea01cc038911321163f8c7da840127d6260c28984850236078c432917d02c11fde2bf802b004e168c9c58a668aff1294013857f14fa43a43acd38b11f515fe01585df21d24e2c2e58a96894b009c015938b0eb1009e0158a0b005612940138a66832b539c4784027894a23ec87480e301be182c0138a970b9600aa013c57f0e8600ac09c80df00ea01cc03880270b46444c8458fe30b0e256c0ca81a5033e407c90787dd23f24fac78193fa832b1d0c01585a300e6422c0388fe300ea444c2c3895b0afe04e406f8027029a067c80f81dd0242483c3eb87e323aa06522bfc02b0b9625f2252c0e301be182c2b085c501be009c8d7819c873b1cac8d784a522d20e74038806f07b206321cec4a5005658841ce85d312150e76252962122d200ac1ce87f70b4601c4037857f12f6246c0c3820114d629fc09c882714e61d544d5457fac4200ac1ce87f70b4e038c06f87570ea60e5430483950bb24e8422f89b711a226f44d384710afd26de22f8ad9147211c44d1c5f3159d2346039806f07fe4404a5288f7063e214415689cd04a2586a3fdd1ab24c1109688094a12d990e761ce842521d21fde015872b0ba646bc49a4425894a0e74212802b01c2037c03a80730bb21fec46887510e9a1d3c20c87f714e629fc1ff90ef210619dc87f48d1872a29f23fdc39d005615ec3fd802b0bbe01d4039874d15b20f6487290d30cee41ea212c02b142e43a43a788d0873b1294212839d0bb200ac1ca88d193fe177c50c44258056172c468839d084a26dc39b84a50e5601c403789a3135d26de3ab88fa91a300ac1ce861500561cdc3b188e510a2108c2e889b714c226a43ab89d911a12986015839d0bbe29824dbc4250e6e26da212c39d084a266a4e6d1b3120110962ec802b00ea01c42ef859d12f50e7601584a501c6037c212857b139a182c1ce88bf8ba227da1cec3850e6e1d8c472885100e601c40378aa7084610840fe831f1dea0e748428eff117e3f6a553c07300e20fd41e283ac939b00ac2e9872b139a46bc48049cd80561cdc2e984a50e5601c403791af22d224140c383512b6d268e1a891af22d247648e94425894a2a9c21289a314324fac20189cc884b2a9c07080df094a106439b876311b244fc2128aaf13920fe44cf4aafa2020fdc4f644258ec6239442888d9105e001c03793eb1392266c1a883911dfa474c08d8423084a3ad49414aa7894a1d5c46889ff27d627661fc89d891a31d5c53f41c18a2608cc0e044a580562a9c25287598b962a7a252c759094a234401585a314ce2a9e015938b029a2452515c07300e2422c1c48fe28eb323445538a2b08021b4403988d10eb612943ac80750d1d2a9e51588d100e601c4a7a83f527d52a1e41c8a4a922b174c2e8891494df05340c34a6b800e288c03a806f09b6001c511845f08e217cc5374a678b96299a525c35307bd28ae01584a51456174451e4a2b8056177c505c5d114c126de3b188db104a55a24d9c5d31209260e33e8ee292b74fac1c4944305ad23ee01596af0bbe177453348d1a7620f4c2528a7d0056038c06f807500e2182c3fd90d51fa6161487147fb95d2177c53e47f79356177c4e444a5894a1d3c01585d114b512963a9802b094a174452744a5894a001cae9802b0eae038c06f8395131e182409c93a108be11c42bf83510ba2292c8e895128aff17cc4db44a5805617444ba437787a60632015d405157200ac53584a5155e0ddc559869d157a1b4c9d785d907290dde1bb89b3005629ac3ab93de86ef00ac535807500e601bc0038a2b0fee136c2bf82ad0ff6282c468898306ee263a468c251005629ac1ca85d92c362af23fdc251000e28aca028ab9094a2abc39d83cb13060d442388aa70d32490a3fbc07300de0ac42bfc34714160c7c0158a6b072a1764a528abc894b00aca6b8a6a8057501455c807500e601bc39e802b155e12944c1868f0da20f3c15882af063e09c4553857f15661a8ca3886d5a7c61d822bfc07300de00ac55784a5130615fc4d983cf05620d1c55e87f707fe282a2bfc75507725272252c02b155e12942bf89b2894b00ac55784a50af6038c06f807500e60d4434786d1157a182c3fb83890da91fde039802b155e01d434786d1070a12942bd94051572038c06f8abd0c1641142c18585294e43c41e996388dab129436a83d314165314b4d91948dab01d403990750b1241f2015c007145600ac553867b8c821b1c23886668057501455c873d00561fec4d9867b13061d84472885111c21e9c1a884a511f601cc037924304a2095c15782ad12b60f4c18f833f1416109c55987a507f60e2437f8edf0daa234233dc02b094a501455c807500e601bc1e782af04a209c483f90d7154e161433d87f68057501455c86a114561a64553857b0ce201bc0158471256d1fee1e2940515721cf4039807100de0ac41d6831f07ea1fec5058a8715661a743d24a87950e01cc03883ad07ea01bc1578251094a501455c8f1f154e18e434c865b114e228455e913f11c2475c2c1946c9e3f5d0ca874a8780e601c4398872907651fee0398071075a) (q (ReplayFast.packedGroup 6 0x2fca2bfc147175e2f2c1bd8bfb0d160a442bf8bee8dd308741f596368d170a445f7837b17f6168c5f985a517be252c4a7829f17f21a8c34e8bf517ee18fc23893810cd615cc0a895a6853f02343c5854315623bfc31684dd042e08a429280eb2e324b2a148c37b17f60a44394875317ee1a64350869d17ea2f7cba18bf885230dec5fd829117be1a9c35086a917ea2fdc5fc95730d9657a4abb8273053d19be32491432d510a7e4a5894f08de53f44c7429186f62fec1488bf90d3a2fdc24886a317ea18fc348866f053e19aa337c37b17f60a445fc869d17ee12443518bf50c7e57bc4a5894f08da15acb44873487a3140c29b429186f62fec1488bf70d32501c5fa42919296253c24883d10e5e0a4437486eb0b2a166c0fc80eb0a8e022c26e429189220f44397868f05221654b14894b129e1a2c07585fd0c0219ba345c5fb0bfe19be5c98bf087a312441bd8bfb028e2ebc34586910da209f41498bfd177e0d4439c855f0b2a166c2ec815b299a5a6c1c943b980c209ea1bec139131d0dee1ec876f0f0a2fe41bd8bdf0d3e0df21bdc78517f245ac3b68bf70e561a5c2b9847117e907b63a7876c828f051c5fd83d103da2fd41bd878517f21a5c1bed16b17ed0dee0a38bfb07a21dba0f6c3d104e207b41bd87750ee64c8c33441ed8e5a1cc43b487710cd1051e33783b9177e3e9c5fa86a30d4e2fe45ef814703da2f5c5fe825f04de1b8c4a5894f07fe02341e7837d17e60f2c5f784912a22136ca70872f0e6205a4b2043cb8b464d521bec5431dfe4de426e844b06c200e40a1837c8543150c3c586c50e2507b64a5894f07ce0d1cb2c83cb2a7207b415086eb08350a86b1487170a7e03ac18c868f09a60ac20a3c1471e063b8a0a3c2a10e5e1cc4394894b129e11cc77381470ae90a86150872b2e590a86239894f129611ac1b086e30d161a34267871726f20a841bd4fa9811a57c27d3c2710c7e19acaf48bf91e3f1aa42388bde87730ee45fd83bd0ea21da43b99321239201747d38bf906be252c4a7935d17ea1a9434b8bdf17ee122c149963d247e0eca1dcc3b90cdf19bc5fb43b987720d7c4a5894f0eaa0a4c1d783b303ee3ea45fa86a30d4e2fe45ef848b1e3e58f40998fb58c8e1cd278fd1931e3d3ea6138863f06f61dd43344fa7877a4712324c64909261a4278fc2ab066e105a337c6990d421a745fa8bdf17f209c436584710cdd3c0e399910f15e6023477f85d317e53bfe2a184de9dc7054c2bb4eb582ae4eea5c9c5cb17e522d645a877e913317bc0cb87e311312d26369869d284913f636993b5150e22a41fa88c728a509a637e944d0cb102de5a480b727622e4a05bc2690d8e2d2413480b7171a1b145c8875b09f92abe29790e089fb2e4c35184fd0d922bda27ecb932372236c41c87392b4a2c2c8c983630e662cd4590840324a2094c0c885b30bb22aba05bcb4904a21b1c5c68eb5171e512c5c987390d8a2e449f386a30d922bdc5b595a516160f2c13780b709fa3de275ac7750ee23b8c5c886cd15ee3bfc75a916d17253bfe3a083cb07aa2c2c5c986992b493b8e31c87410da6440c543869711520fd48a688c717261bfc1ea97409d6b1a649da88a111c2545255ec2930eaa2ae6323868c955f17145c04a6b8dca1af210ac215124f104421a492387ea09f41d7463d915a23d2214c4290ebd0d8e1f38a6a84d32d249d88b3504d22e345a48aaf11b620949ad825104e22ae2134cb491dc62e4c39c8aaf11b244fc47087a711b622a449289231d6a2e441348af72b4a2c2c1e583e706c61bf4a66877d28e2141c0f383f5063e0c8c19584350f861eec59a9425164229ac53982512432196c9da93e70c7a2e3c46f914f05263d321c1c4eb0b850d8e5c987391dc63ad45c88af72b4a2c2c1b183cb155e236c41c86d10da62e3c32386bd166a0ad418983dd07ea100c590835f0eaa0eba1b1c723069e58ea134cb491d6a2e447718b930e722abc46c882f227e236c41c8825124e00ac16283e9067609a49e682eb056a0afc59a8abd106a4eac97386d1171e2c2c323934507964eb49908383069e1cb41b18b2100ae0e3c01c827d08a61a5255ecb49124a248c2018405080e2c841df8abd0da62e3c77ec29305552af646c913f11c21e9c37e94cd14ce51c2134c25104d22af277ac1e70812299a75ac3470f1a3b8c5c98739155e236489f87150da21df41fa8ef515ee569458583cb1d693bd61a3878d07d210dc1df8b21284a2cd2771cb931dc62e3434c86a3171e2a9c5c84ee3955e236c412935b04a209c455e4edf905a495275ac3e7086d2abe5578b8f27622e4c8dc95130d422e345ad8b6b0b9a5cf45c04abd966a2ae692a8b0a95671a748dc4aafa8962e4c8dc8aa717221aa43518b5b2e062e32553c78d068e50c2543d3ab2476440a53ec3c1043a10d2539c3b7239129ae1db932094cf040428391f094c3491c1ef4a2b80c25b6a50cc7452d89285e2db8fee94171d148cf91ba93ff07a404d8113243927660f4819c80fb019c03e49cd807a04740d380f7032e5c4c03d49bd83ca160cb6b49b78a2252424c1c5050b0a52424bec50b089212024adc4cf25d123ee08e81d5032d0936161824d0d75234630c81db23c91f3e01e87ce8fef042428b9201004a13b23acc6410d79161e543884a8aff1cf4ab191d4894b0944157423b95b6) (ReplayFast.packedGroup 6 0x1c341a64f0d81fe4c7a6ffc3e714e537f67868dfd1bfe380a473c6f10a461b02176c31105d9004e28281d70952161447380132e71239e25488e6a573148c188976691cf075c2c288e68747141425092b885330f1421a4247848e0e8c14c577d8d920bcabbdc4b30905492608a9248a6a314842df84ec91bf4d4446f8486a15710748555203a40605828b0c1db22c149261889248aef303dc03d577786060ae2473c8e709015dd62259486ae835d0429a577389424bfabb8c7df111e16a2bb7c70d0aa5480e9019282aedb149c24e576b83ee05cabb4c11125510596281844509cd003e007801102c9458628391608033005c00c81610fb60a0abb3c06f021a03aabb2c095060248ba13cc45704f100fe01f80fb00f55d8e08086fb0a71203e18182b9101e1b82770c0951dc15d8616388b8a5f74bec141575f95b6292a40fc41f03b2207abaec3f101560742badc575235e4e921a4c3490e3a043c15957598b9e3862babcd071b6e0fdc6b25755aeaa32fc2018d1aaeab0ffc1fc8caeaea713449934d0fad3e343aba8d1391a0d5d3e65e84031a311a0e31c8682a713450c9c4574d88aa15caba5c0fd265d5d262828621095214e293bc0ef24ed0f4627783d12e8321e4b9ec86309cd0f4627783d0ac7758ec17852c381f6130c9618538a4cf499c29b4ab98dc62ae2b9cc7c511ce414600b8480a053085c3174fc19f824144814572d87f20ffc65656c187fe5b027cec7851f395ca60d4927cae331b14b7286e70e295c0e6f985d11ba15b6662a92611a5157ee3a195faad8b58f41bf56af998e175458d56a5aaba35d23f2c7e5032d55be1308f1a9517157cab74921899e199a48cc9210b62026404d8919029a2a2ab44c85124e14cde0c79337030d50b614982b095172a2c0e4492192420534a0f96889243507c49052ed813e02749764921ad4a50b44908a8b843e2a2ab52d41f0132026c0e49689a85a2482b2cd139234644ca48cd42d12312aae2e58aaaac9f507c545ca8b1492172c5224a8b8b9a1744545563b803e00bcb1d56418e6615d2a13c3ef02ae509a8e8d1d1220158ee19f827aac730cfc38a53038d924c0aa41c09f013a520ab0cc3532c3150d606e80db013e0274a1a5637835208129abc3e926ad58a6149833f078a0aaaafec6cd272905a60a1816903153f2e2e48fcb0b8557c6af88d4b0ba62ccaaf8c5cf0b962cd2ac1cb8b0ba639aa6ced5830ba6173c6ce55e5985e3504a868ca8aba717442ea8b34ab6f027404f92f084ef1b3c23b8276ab4f0bc40839200ab4b0fe4b2796cc86af0d5c09d836e8b0f0fe42c396ccaa37326c649869d192908e6119823906d9490639f92412a4d5456391836caa23217c444550f8f361212a7ec07f25334a644be54e78212534628b854ea99b089431854b9816e2e52a53c5050a6952763078550a923078cb6b548d81f65ce2a38c4f1252151b61159636a8a7085c2fe8630a89b1cfc1115443843a5792a02cba10d2e2e929fdc337051e0ac29f1d3210e254eee2a3871ca75b1b247eac6470d790e2683f8fd50712430a9c8c3f72266108415a951aa6f3117c302535d8ac215d42e4935b9dd2170a9aac257053d4b4e01192d2a647064c90448b7916e00e2990c5292e514c0604682ac9d77019c75d506f86060bfc17b906e9d7701a40368ebaa5eb186c10452ef8abe5c328ffc11b03ae47fa96dc179131d4b662af937aa56f263c952c05f0ae5496e201835907b9496632396d8a49704a409685c4a4871b8c9a2523f839242a40e55223a17219dc838521d8e565a9290cc7532bde192401c520f81de01ea905c519093547e689983f724b547c61df8efca3b3118c32c51d1a94251528e2d2ef0de11b5636a870292cb2b344b282571331467e07881b112a24bd41065193807e01ea40fc2090fe6207a57ac5cd15e945a60908160a29b0fac3638776a22719043639112a23704840cb42c18dde0b0435e5113adca4a92887c3eb039943dea0182c29d63148475850e98a425202845c5b1033d42162288478a04309247f84ecba04212c42578ecaa0433b242599020a10716142d44edd899e3b727e4c1f9081e3f2498e504b807601ea80fc73f0e7a33227f2c0d301ce153a7f1c98f0f1e063c31881870aea0f040fc8fdf826605ca7dec0211f790f7e1ac83de9f9707d40ce4fc981ba507c3064fc780c200e423783b8873f0e941cf84349e6302540498f309f871f8c3f746638cc60ee27dec03508f13e9e01b803506d2488a78fcb1f0b9a2c72781d075071242e277fc85d0f7d3b9e3a895fc9dc70fc436494d097eb2d945ad85dd16b12e4e07f92da929f412c87b494b8a3e114c24e489d8cea5234402889d0d55237e009801911bd219e25493008f37219c370477b8d964e1a3acc6c70eb10e4e034806b07251a0e34c86828d171b34925455b8fb21e6c2ad96d68bc31b642f0877a86f705b40c6429f853e1c7c9c8429fa9721d820a3c37b17f6051c5fc86a30d3a2fd45fb863f053e19ac128894a853f0dec5fd814717f21a8c78f8bf485230efc1d783b30562103c1a2931c828f1a2c1bd8bfb05222fbc39e8147175e0a7c5ef86a70d422fd45fb86cb0c7e57a41289259177e551cb65432f81f20cbc03d494b86f62fec1488bef028e2ebc345873d1d464fea2bfc31b04790a7e148894b129e15fc5f885cb053e))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1ee84570fb63b5abb5c1312ed5603677489d90c5d602e2019256b013100c8dd4cf18e7e1ce467858078b9a371ac02c73d0e72391a214c6a90851600e0a18151007145a60ea9168a7e3044c9f8463d8d2e18f24e6c1d5139947761e991dc802703fc009577383ae058aba4c0ff2e9154fe3a1953e8d071cec341576f81f24a0a7f1c22b1fc50d061f58340abe71cbcaf954c18a1653020b2c4ef02c900fe262803eaa570454bb754cd8f1e54aa98fc78f2999448e2a291229e2b1e3478a52b98a0a5dca0acc3ed02b11a2e04f92b88cc7045498f42c18c960b02121c2430cc50d0e1a1868aa41f00ec90746498ea619229cec517273926de2c089b691f7069c47d4215878208523a3c75b0e8d07a60dc81e8a62f1b1c98b52438d8a490a798c0911e614ade2af92b6834707c40d1573780de5cdab5ec3672d795ae636296b8ac571424b15467f8e7a19faaf9c56d2be51d1e39c8746ab370d94acd58019ba637a42ef8de0afff04149a45637899e4b5aa67c55f2362533a253c105094d46fe02e91bea2d303c4b1b445783ba45a21d5c3ab08ad5ff61f896e0a33708fc8cd57fb80b6113423c57f980aa135421e966504da11e422791aeafef07cc9e3522181e6488405157f582aa05147725339a6723c4a908c44b24215fce0a9898eaf7b1b44ada52b3af7a4acabf8c6cd22a54eee419838ea3cf100c8f3434b8f1a0d2c36593baaf9b5d14be683e68b17137c96584dc8763155c2c583b082bf100c1ac815eabfb0fc4afe57ef84024742bf6c15108e615daa50c7870ed54ede3a183f924e252843bf4fdf9fbe4be42ba537d8f1e0fac9db937cafd711ac2b957e9829a063a9f2d3e50ec1588e09c9622a9931d4c24894c8afcf1b4c41a57e5ad122392bf1c29329e9165624887530b295f8636987412f915f7e1ec918ea7e314749f857dd931e157c8ac8572afb755ec9b257d9ae8e5f5e45c9132af27498cb66433181fa0cc2a54c3e90f1a5e4a0cec73306ca0674a5457d58e7617cc22f951311b6181446c529b84ae4a6a1b8c65b28520dc2be9ce7f03262ea290ac09100ce03bc90a576f8a3a5dbabe8c7530b355f3e30096c2af9b14741f4953926ea044c9f8463d8c72518431e847caf971b0435d83170de15f26a1d86fc84d31b4c13453e3a7c61c72404c0951011165e99f8596a2b318b48ac8630af8f1d3cb0e57c587862f521b8c35306e15f0e5f285d117bd5f062ec8efaaf7f4a9c0c257bd8abe263c2b9805f08f2112c0bc859a84cf0d7c13351b5a36a0e3ab40c6c72d015e761fa979caf770d64469547584a6184430a94749dff011c2338eff0149518e12b9462af73095cbdbc8a9104a5456a8a865aa86718dc38f94330d795ece1fc91c127d6239430a97b28c3b15d409c861d2c315ed61fc87392f621dfc9f588f70c3a5ece42896cca59b282c47888f7104a20e442892cd24c15ec62ec8615274e06442c352cdad9a4b34b755423a8464702bd7c5a723815eb6bc0868caf57168c16b57a987f2495a40fce071be6168c6ef4331903e0cc2bd3c6a50d46381abd2c345087d4af674e92bca7bb14149ee470b83ae0812383c70b0e0e1ddabd1c7852c71257e1a9895eaf43115c24a40b5820a02d2b9ac17b075902fe2d488891116217c3f88481019202fc10256c58a2218642c084812a2216a2b54c3f7080635fab53c51709d91f3e08e87cea7af14349eb4057839a015c0e5534380ba01640e74711a68625f215bc2370e220adab21c28b2d51477611391dca2930f14147840f2d4d124e2fd862f0a3216721d9c3c502da1d5c149805322920eccb53859b0e621044249960d2d6608ac041818caa330f3c0a985750e66158c2b296c4a7531b249d4535b86be5becb214f1587d23c528edd35b1089067e094819ea393015ca8c41e9825207a40cf43bd877a472274ec78b273d014e3a9829323b65a9c0b687330e6216642cd92d50a4a07ec24980eb2d660c3c041805305513a663608e958a4652026fecdfd1d2a3a6435386a11d253a6674a8e9d1d31452e2fc96c29d3b194474a8e9c84eb09d4353914aabc71a8c41a466ba6d219aaa31c8a9104a518c32d54c78d9a09aca6352fd8abe158cb6551ab8d8a490c92c915d292911b6b9a957726d211b4af14a73aa4e46aca6243e78f1a1b341a1871c87771b9c97e437f87ce0d8c02e8a72829f0d7c1dd814f06fd5e7e1e296a6af3b0ad41ee537b87e2072a54fc73d0e761cfc39c8737153e39ac7238cfb1cf22a8c0b6829322920f149bd859b2d520eb42fd84932286020c029818d228a0aa2bcdc77328a5014e02e805303155e662489498909f213c37f57979702175470b45958abe1652891c2290c5d42d63b88775086d42be85a91230dee42ba85ac6f50df242d2bcac5db1cc1399e7338e451cf90ec6395873307614df63c783eb26f95e4e1a18436af231b342a742698d2e18e413450858d8a26fc84286ba9dc30bfc770527fa4fe0db2bc7c4710aee1cbca59578d8da21d62bc5c46f0ae55e2609c91d4a6c30fbc9b0578781fa2062bc2c3910b0646eabc1d25b24a20ae43f38196a8a31b249d682eb0da251421c0c72b23c509d6353866082b309d40ac8380a9b353640154109821202babc0c7310e520ebabbfc6cf04da538abb3c50703ce21c29f8c31d27e15ce61f5843aae0307ccb80531f8622) (ReplayFast.packedGroup 6 0x6562fd823b0ee60e647d8824918560fc41f68775058a0df44cf8c3d131e157c99391590bb20ffc8eb825323a223c40fe88250c6a065435486a31346501ca838c349347469c616419587fe17648eb88f710a223cc41988f1104a529418f91d103fa094c48c85fd0af60654c0a8ab10e2a4d4c61686eb26dd267e6b68c3b104e469c0fe88230c6244fcb2b41959ad630e40ca91008bf730ac1f6839907e208ec7d88b17183e267c2ec85fb06fa1fec59485cf19f1267e3b9863103fa0df4b0c85fb984a173c57f4249a95a535c1ca85d907d20e64209807500e630ac1f68249131e04e42fd93df13da272456c8ae913361cdc1ac83f7244648f22fdc07100de0fb409c899f031a07f48e84249a9ae09241ca85d907d20e642098071047652f40378c2b0c1e15ec1f883ed000e532c0c38139264e16a444488830faa1ecc2fd94ef147225c43fd89d08bf7117c2bd9407156217ec5c88ad913462ba25c8c00700e201bc4cf94a507fe03f49418eb908ae3b0a4cfc99f12d21fec4e245fb8bf64744662899e8bf701cc03889c915c62ba456786a31f810e663ab87732f364c9c9ef97dd25de17ec68f86070c6a0e641148b909a3f4bbc993844b131e050c3ab93df256e157cbcd83e92b3600e406d841705265e7a68cc42324c646e2662c3f92c32108c424913f23ae330e64285cf162529865308b14994b0ad49d64c3d9aaa173c59f4c2b87d20fc411d8b4798562d1c2e68b429857173c2ea8d8291db57a431f846f2d2e46fa0bec17d0c61109637793448733036c0b692b7131e4c9c977818108960e62124d79b0ee6092431686350bf610940b6875704524adc4c7932727be4bbc0c0844b11da2e4648c80ea91db036c1ccd143073110963b982490c6a08ec1f883ed07d21094a659088884b1dccbcd84130c6a07f431685d9034210945c88ca5185623b468f4b9197222c5e65585cf162d2e468e88c3d1ada23b61a8873f1a3110960fe88ed17220fdc9f0900f084a5f4a5c8c8ed1722307e67d85cf16552e46bab83f9165233e40c9900e91db2e446628cc3183e1ce44764d1986fa474a5c8d4cb201242fc15b84030326369a58cc2b725451c4612e826b00710adec0e82b716a50e663ab920d2711092611d83f107da0fa43b982c5131e5f749938ee90c4e4d2c12492db02ee40248218f7703523bca124d32722aa1dccbee8627131e3ba495b860f0492060c80493270c1e4adc4c787732fba189c8aa824903064d2c7bb8773131e060cbee86270c1e15ec7e884570fb21fc48b49042856f100c58c4249a696157c2bd871104925f449778413056e0e6422b8ebd1f7e06a476a43998fb245f43f887b322d24c4c76842b797223aec7a38f2b1f223a9c7c08f8908ae03dc28587d91d565d947a991311ec509262af857b00ea163c303844b1f6a06340a183970732600c1249403056d0e66017809d06d20e6415bcd191e563e047b182b71ea534665c88d191d7a3efc01d97289a33115c3ec87f122d2413481682b7204d1c460c6934b1dd2050c2af8fbb1fd6405479e8ec903ae03c401d87110b1e181c22580751a320e5c765802f06d20e647f84ecba042600a68cc55f12325912388cec90af6404476587109723077c0ee8fd894c3173c643484583fa5c3a30ec4231096213441288dd26cd08ee3b9823b0bd34ccc4c7423b87d20fc42f4856707da21143a98757047660945308b911a32174c30e95d31661187630e97b29a33596c2d3857308be174c5878b050be6501c5864b919a322986c1283e907da0fc42f488450eae08ec3a98b9114c2557a5c8c3e907da0fc42f488450eae08ec3a987290ace322c2b9930d08be17cc6444a61ad1e298459a8b8f16422d245c8938b3032471a530d68f2e5a2984c1951db8be6355a530d1db24c2586441181ab14c1476e0d981af0b0d08eec1385b10af65a7c8ed8c8f1aba36bc680968f259a17649d3898f032204e411d51dbaada55e42d8857b0ba6476cbd88b3c908b60944229828a3b72cf458992cd1651211642297b51a330fa41f8955c91db5e244c7484587d20fb4bda83f1305e1dcc3ba8d190056159c2e285d9108a5c949c585730272113402f88ed25de51a423d91db280e133c24886b31b521c4c6d5863d1b5923b66238353197a0dbc20188ed10455ed6bda83f107da553abdac3f1306a174cbda58358ace60bc2e285d9306a530c1a988f1104a558c1b7583587e260ceae98d38b063356c34e8d58af6b1744bda8b30b05f0fc4c178ee9271560be1f8933f305b159c2cc582baba634e42e98b30b05317a41f8956ab04f2ea42e98e90b04b0fc4aac58238ba62cdac10c5d10baa2e42c0fc3f707bd596e2e98b012f662c0aa80d5012cb560761fc83f7165517a63b985e8b0370804b665037a27e4fd2819d03720661bdc82c50378df61bd481b45978ace165aa7bd4f730215e4ebc991c08b2f165c2e152cd87ee0d649669100b0330ffc3a287730eea208c412913f10961df421098178da20c7c38a581586a20ffc4f294a5084646541b7973b01fa0be491387dca3b7159c4c7981525de476cacd939a86030c141809068b02b159cb92898f2666600c1ce93de8b2f159c2cb93a6872f0e5c20947fb8ff6530ac09c1a72d995d5e1fc93eaaeab5d54bab5333adf217d49994a138322284ac08c3f91495603ea7f8b988fb7)) (q (ReplayFast.packedGroup 6 0x1c40378187029a26ca1c5c0df030200ac2e5938b135d09c613882ae81bf129406f80d100e201bc1c5818d029a08ba252c07500e201bc0c6821f094a1874977891b0baa28f230ec9c5094a18740378071122206341c581fd027222fc4b489ab104e29fa4b4c21f00ea01c403789a90b391876488838b02a625eca03932729ae262422f85f313191296252838b02a6266c781968512d112964e2806f00e224440c6821f03fa0e2c09c8075094a3aac777861d2e393bbe03a80711f9e3f442c08fd29d5701d403789a9a13a137230ec8bf03fa1874039807500de16142c18eef20ea435484e90d101f63aaa30ec07500e218747da8fcc894b22fc039806f07ea1292482c9050baa26a24e2c06f00e206341c58fd702a626540fe8139117e5a1457488271389052e0a58184a283076c1024a9794b6173454b4f03917e038406f838507fe1064781490b8f16242a252c42310962094252837292230e2c003814d1222175450e4fd98b0a41ea781c0711e063f342c290be9faf5a147eb4f0380ea01cc0388f029faf07b47ec80df01a201c403796d326713c0e7818fd69fb3463c0f6802692171b34b9848bf921622fa4fbcff11fb1242e537890b0baa27da537c07100de087c537510b8c721a5c32c48bf917e00aa87ec05f2c0143e6113843ea1e3054cb20910aa1df175459b50b38ba2348a856d3bf2f7d41361ac8353184d40b68bb89bea04f11c487c8766a0435a5c2b891be917713c445d50158dea1bec859501181364dca807cb41032635ca79cc091012e3ce22ddc5bb0a425b227ddc09b228e3eec0cf48b78eae166ca708733116d33c639e8cf0a0131b3488e48b7ac0e22da7f8cff10b12160c8774ff1a1e2161487e4feb80da144c9164469809611a27e0c1a522313efe17787710c693eee39a856d8ade15b27dbc21f26f515b62b6803888b31164b7d4fb58b0a42e27d8c043035a4f627c4c5090df214e22ccc111085a0d320bec7870ace42243a785f502fa16627bbc63503de18b27afc641084a5f2a7a9c5d10baa52e27a3c229022d3cae7958d7a9e7b358c6da94c31d353cae7018e0518b647b46974ef3846e0bfc15c4cc391f65c4c6614ed18d92193c15f86bc9d9760845b885d31c4d3b268b896709d8702747db4ebd8b06115a75dc1f326752c6606980e70aa50ade58c82b7167d39267248e849d73193432798029d4f44e48a094c49b3b37242ea8b5c827f04fc0e44d6d9bfa43926b5c64d09d61b0a68fd1210dee42b2662c58512f9330e01e80f700f132ce04a82f7245d326e04a80911ebd30f639985630aca58f49b04c3ba44a4eaa61cc5bd1dd215d2615c5810b063f5a5c8c72d0e621a325c4c25124a927461f88b730b9a0fc45c4856113a215d256cc69b0c7247624e8c3f117122cf41f48b5107da2c4c0ca8b7f02722b644e8882324c12e3615f864f29e12b661fc8ba893a3491c89f8a4b03223bec5d485d90e861dfa4d1c5cd17112486368953e906f46d4211475d8b9e31fa0ffc74f256506560ff819530510ece8d391a9303d08ee1fb8837303d07fe0ca823b07d20fc40ff8d9c8733157c2b992ef15b24b620ffc9d107320d4c1be823b1242174c0ff8b91247907fe11d837d13a20e645c689210ba6498441192471fc22094425913f000e0b142bd89a3032a246435486a118561d741d987fb2c3260441fc92710efa076c0ff819325ce0bdc28a8a8510310ece68183b31d1530ae11d837d13a20e6449085d323aa2e462e78a9e924327441be8399171a06541f88b911242473c5ca4b9193a20df41cc9261105a23945c6819504760fc4bd785cb2b052e3611d83f1171a1f762e987dc971b2e340ca83f11722173ca038b5a97232e340ca823b280e37825c6c19504760fc45c88b8d0b9e398a5c8c9d107320d4c1be819504760fc45c8923d153e17ee2e785fa97231a645c88b8f0b9e39925c8c91917222d6c60fc5cf1bc12e462af875300564c9c4c7846b08e61244af7859b024e00e256cc44b2d9d29862af898f25de4f4cc0149edad8234ca4e8c19504760fc41f695949393450c01c864f28d5267e1fc8d1892431a9c3508b8d2efe2e3a3eec5cb0ba22da22fdc5cd16d50e6611d83f12be206561be81948493148c27641958bf630ac0ca83f706b20e647d8823b0af60fc41f6824919860dbc4118825227e20bc923884b22660f7c7f097d30e8a5864659910113ca49c428a83032d8d09262fd8c2b032a0fdc1ac823b0ee63ec4124857b07e20fb43ba82c50e7e268c4e889c914c22b6441c83df0fba07f4b6695a5198a502442685d902b620cc316859d22e20e3c2a18491124219d464d8c928fbb246439f83f706b215ec31886350bb217f429e94c3198a529450582f501fa115c3ee899f13d92b663b9884b11e2108c42294c293a31cfc1fb944d0ec207f446d88d90c6220e489f85d907be530c58a8193190d2726162857b185617ec0ca89a313921cfc1fb83590ee60fb44e886a713da2b64a6185d90c6207f4b6694091096213458bc83910661f6c1c74ad999325dfc64f49ed86b223c4479883910660e3c3ed839093a30b142bd8c2b0bf606544d1823b07e20fb458285cf18a527261f686990d425a3462b49a38e7e0fdc1ac940d06de48f44118825105e491c42595d907be108c21082f9236e048407e81610fb61f744cfc69d244d) (q (ReplayFast.packedGroup 6 0x1b0a7b8cf75216613c42778f70a167431c27c8f729eeb3dd486d84f32191073e01182c280eb01d40e750218b7a47da7e7d38b0aea15e42b2856308f23f3c02d8074a02347848874fdb9b9e17346f34dc99bca17346e644fd89fa3722663cccd0ba2331a7ebd0b31a513f4e6b785d11ae93f4676191ae9f9f43f423c4fcdab9e31527e3c5a32b0d0e761ce8dec9f77373c2e88df09f6b3154781c5d1189d3bbeb0b8dea841f063c0c5820f02e5246e6958df91bee35dc667891b18ad3b966f685a31bb124164828d309dbf2b4c3464ec38e5e4bf2495c0e512552b7ea13815715be15d275cd6ff235e053410f85790c6a18c402d85bd247d3aae6f585cb1bc528c61a28a30800f001c8104ea9800e52126e2c0071d8537060039010916f001c45b4c3d800e3eea2b6c0070ad92ba60038eb894c3001c53049c9800e2722571c007237d2b7e0038c3c8e23001c3884ad5800e600a476c00711d92b4e00397f4833b001c0ce4acf800e4fc2564c0072fed2b16003937c9583001c9f14a97800e5f3253fc007253d29be00395188cd7001c3354a5b800e3b9252ac0072c89014e00380528cdf001c3374a4f800e4d6a1ddc007077528f6003921e9457001c5154a39800e492251bc0072d6528ce00393689463001c9504a2f800e444a513c0071f8d288e0039584943b001c90c49ff800e5cba4f0c00713fd2716003932088db001c23649b3800e5b6a133c00704cd26be00396aa86c3001c1b049ab800e450a4d4c0072c79269e00392aa9337001ca814821800e20824cac00727dd264600393c6931b001c8a24989800e4e624bdc0072699084e003821292eb001c9a94971800e45ca4b4c007260d0ce6003833881d7001c075453d800e14f201cc0070071251e0039136926b3b7c4574695a2ee1a52497c3ef273d24ae00380e71fca4d8a48dc3f70e7e0d4c91e88d70f4a513409c8191065207f49bd8be6922b09449e64911856a1af2482cd2b0d4634ba480ccd30d46335245fcd7b0d4635f230ec6cd2f4513f62e68de2888717542e78dc4885b11dca3b857687ab5b94083834c8707001c2b6838300710f36582825716b90e762e88dca8717001c9584389856a5e32186c3d3086909c6364877682970fc45e440759b820742039c78b2a4101bea0d9488804f04541864007804e001c1ea806e80e31a5c27e406f804e45b400340658f1e4682014c6a326a900762218466800f001c00e806529dd0076003861d004e0cec1e9807300de0abc00e802904f6009c1e9814b00e201bc03a8153030901d6013822b29b1001e01390f1000e1874013807300de0074014833b07a609ec15740078c3a09c4013807500e601c4037834707a60ddc1c5842d073a0eb40329499000e58244d38a310d3a0e22138c02700e601bc1e682708d231e3c11584388c3b009c039806f07a60ac226ec78d2725109ea9d83cf8272155c2ba43958f1e0fac91a420d8bb24c7a06fc15701bd081e2ef90e28177083405d82068297009c038806f043a052a1c5c02700e201bc115818c855b1e2ca1c42a59d524662071c505090103862d884ec81bf4d843998576804f037c1e2802681a30fc4175402781be001c01380d107b228da068c0df004e03840138007134e0d4445f873f00e601bc06882ad04a2549ca868823227e20bc51c83ff22025e142ec83951445034606f8027000e269c45f831f054a03444259655147103460138007134e0344071972b0e5e209492e91a681c7001c039806f145e0e2c920935504a2038a1c5c007117e01d4039806f0d3228c43478a390da229cc128825701c70ab419f894681a3009c06f80d101c30f3c4b840d1800e009c51980d1145e1a8c039806f053e0944a4f8007004e269c39f8351117e1a8c91e81390ec22394428807100de535421340d1804e037c0038a33134e22fc1e7897101a2094413696690652550c51c40d181be001c01389a7079e25c41a8873f01a248f409c8a1d0b9a4e2c51340d1800e28cc039806f0d3a0ab430e8a3080573fc47ed4027804e0e2c015806501be0f641e78251117e038c070807500e601bc26d845f01a25cfc36891c50e6e13744ca8a7315d1137645f84dd14e62b8c9f38ace89bb26449f3898881a3034439f84dd12224f9c34e92411311137656993e7158103464ca8adf1592583c56a4027803a037c1e7802b0052019413d82a52012009a032c07500de5122015c0df00e601bc01580d1055a01940c0c6cf08e24cf2068c181005603441c580df079e0f64038806f030e04e426e8691126a175452d482788be4e82348c73f0ec2236c41291a7120217544ba44dd827201d4039806f055a137418f852b0d2224bc2ea8a548d2301d40398691234e20a43d387010da21a3c4138ac90d3a2b02413c6a30d2e2b52348c9950d4626220c0c02b01a20e2c06f81fd03024e2c2ba93810af2117c06f83d90d222a5c45f807300de209c156831f084e213446e890515a61a8c56049058d3a544c5624827917e51341fb8905104d24462f98ac4920b17cc4f048279256175452746918e5e1cac03a80730d211876bbf80648057034403a806f09ba150c48a802a81a30344b3c91af0e664d8401340d181c6034403a807100de05340c3821f0aa21372143c5f308be567a013c39d00ea01c401382870b39129605d807a87172414537838b0056) (ReplayFast.packedGroup 6 0x20e4419838f24a2496c46a81211dae1ff43f183b516a92b7e11d879516ca48345b284439236110a186c22b061922d62fa982c8fb71e54b57423b8f2a06bc4f696af25062b7c45a916d2d4a1cfc11d8b170fb608045fa85d90b9e1dfc6f088f12716209409c81532db12fd63ed820106b21cfc5fa92511076210441c883311ee3f1cbc28dd497eb06440c98efb1bc11f6e1ac873f084634648e89409106e212c34c85830fb52c5e1ac873f16b6378c1e5861904a61dfc505869911e22c5c479423b96ba37ac100823a916b47049f588b511b623644728839117e21441ef8bf5032635ccc0d8de095bf5abc39f89ed1bca0cf456f8b41187217642e7877f1ae623c49c588250272054c8d38c3e98731e2c318862d28ba451256fc78b0c1e1cfc61c8adf19aa07f431885d90efe459c4784adf86b2183c39f8de303fa18c42ec82530efe5294505869911e223cc07e88d5107220cc102925b071e2b7c3f84de386b21cfc68c91d12b4a502441b86990bb21b440ad858304fa2d7c7648b5698731e2c5ae823b03fa18c461c85cf2c26378a11dc23b120a488a6f2c78b23824fac46d88d90bb220e486788bf07be379480750cfa19e3442906c5d31be5459e41c81ab07bd3f363c5863099ab0d6439f84231a324744ad29409047620dc42586990a2a160c46a8193107217bc92d889b15bf1ffc76b47db90721f6a45acd11165e53b469447958f2a1ba40d7481f89d61aea3cac9ed035e335440f916723b21e546ba83cb236235c23cac3590e7e3aac3ca814d236246bc9c5855715be3f3490688b504a54836c0085dd0bce37523cac1a50f29476662981aea2cf06bc4f68cd5103e314c69483cb23623492867d38f29d1207e6998dfb1afe314c86791b1103d433e89c94f311b607f441c83df029a06440e5937b07de2fb4a998c5e9f8f0d6439f883111b623c4ba383912a261df413e815b243e37b23cac3592272477c7539793282a236c47285151072214492d96eb24e20bdc3ca4de58f16477c422979299ab27b40d78cd718a633341e591b11991314e3c58eb8835f06bc7038d3118a62d8c2e78de70ba637c448d8c5d99aa35f445f882306b224140d9836f2716054c62e48bf880644fc92391bb0bb222fc1ef4c53835e314cb7b8de698a706bcb374905a3a208ec2ec88bf83223bea0d7c8bf035e241499586a30b9e24046f2491b8ac2533461c9610920b22fc6ce49018ac24e2c0a19262835f22fc5378901120a246c1ac8fc70806483412988db0bb220e41ef81911df6497420182530bb2483446d883907be064477d882506b24a8c2e781af06de314a7e3c73f16ca317c91e85cf0272332e9c58de89237240466b8c21239e558c66549059bf6333c62b840311ae094c0c897c1244524066538c2d0e7e0d4491e956322cd22fe48d89052432240420188bf1f8e1a8c6e48def079646c46ed4fc788063724755cdeb0796561a6e4c78f1d7122fe48d8905120248645378dc9117e1a8ca80835908061ce40a691b12dee15d46ed8de50aae179c45ac8b50ca6586a6e4c91b120a37f448c92251b923f1c6f54dc9829a46c410f85751d7215e4395872f0ac6433c02d95bb051a26ba48dc1a514de246c8ec8eab253e4a8420182532546176462d88d703223bec6e452a388060d6439f920d284a094c46d88d90db6176441c882f24b649441c8838f0322078409082371df64a8a950cdd10b9a5bdc6f4529f99ae334c94f83f5184256ac5de833b2492331a94fcc2119ae4834ad591b7106a236c5de8cd1247f1b4441c8ca525cd3aae1f58dfb199e315c20188d7239e094c0c881390bb2072c77d82251d5547666958d2f194e30b469995ab179248fc19d83f524923f5a48dc1a514de27b448d920d11b6236441c882f253e476439f835907be0f741c8838f03220bfc0ee8121046e4a84a1282530bb2145477d92a31af651343d2879581fa1e52951c25307be16cc62995ab2f054a8639f8c5f1afe48f49aa944d02722fb40fe937aa3b3483446d883919ae334c61091d92b56473c52581fd177a04e40c8937aa53f483446c882f227e27b469789d3194e30b46998d112bc61cfc14f95d904a64eaca2687a50db257d2537c91914dd4a0e5b285d51ba1498eabd8fcaa4bb2d840c98de4a4931e3c1129738a47f46e446c913f2bc6094c9d586d10bb234b432386c91da2461469485df29ba34946938a8b246b5a0c1b4522d856a50ca913c8b92bb13b8620183590e723a9c89c94f311b6236447291df03b620e441788510a2a496c1c7927101fa3b82912c901243237dc6bb8ea722721bdcbf24ac5844a5084562931e841b08341295223aa0a378a90fc6d11d9124064808ccea43337ecbd38e04a41b1d848dc873f19ad476666b8cd51a3232d2377c6ed0dde03aa4f6c9ed196a27b4b548d1093db27b41fb96c119ad1a5634a9344a3a73ef475451c78baa373a8dfc5d51b85468622191a0a36f18e4bea4a558abe29528dac9470ae946a62e78de4a3432d642e68b54a2e7174c6f851718ba637aa8b6cb2f0ba634a2665cb1b0b9e332a8b3cb2f0b9e349a8a3d1470baa174c6e351598d463b2a8a3cb5b0ba22d5219ecb2f0baa348a199c333067a03aa8a2c5cf1ae5450e2ea8dcca26f173c6f1511381aa459a87ecdcf0baa2d8a863cb410baa35ba859d38b0aea159403a4f758716)))) (q (q (ReplayFast.packedGroup 6 0x40240418347042a0f0421a843727f60c6cb9a4437923210dc4ff8434a01343e404183470e2e1e349c38775077e10fc48c9009043a3a1a8b2c6a11d2d39267248e62a26f05d41d650f9877e43e2891c21107d6066402bc0572436443a889c5672f9d43e60418347216910e61088438a16b1e3485a8714849b093435f50cf8a9a23a408a843486731e3448c833901d63cf487c44378f1a3cf421b505580b60742807c6c50dc61c4a804c411081e14fa7e8c5610e693cf63ba97209dbf31bc2a3c5d11921137e239854709bd3ad64a38a368a8f01442bb453f8a7e151c0754eab8eea5bb2743d55b0d4e451a4d3cad3134d379e3058de583ea172262ecad50ae92d662a480ea95a74a942ba4a4f867e4022509ccd51b5127262b08de688eb020c1d5c2930eaa2ae2137d6491911020e3ad808304de0eac6fe86990d461d6c9938e3508d611d4246c5d5173d11d648c8475131d0dee2af8919078a023497791b125b205a4bf6837b091a122401c9113132a0a2c158465388d600e21d5c26f0526192456f816e80a70f14029426f81061a8c1d586990eb637f413783c5011a194c5cf875b0baa38d2329c21f2fd10eae32983bf04de0eac0d282930eaa020c35186a7201e481c8b69167238a46a2329c65304dd26a62f394c28ca70a4c3aa8919078a403c8678ec30aea15cc0a88a5b2d96112cb8443ab875609bc04186a70eb645b49958dc904dd136e412835324aa194c46943ab875609bc04186a3219e603a1d5c26f18ba3f42137c0830d321a8c1378de51d0d091e48c828f0516091c01c846b0756136a26cc529062203aa137c0830d461a9c3ad826f1bde48646ed84d90ba6603a26cc2930eaa24642008ec30da23b7c2ba426f8eaa2464149848b078a0234807942d055e4154388826f22ca0d340698115266e4ddc2b88ae284df122c48c8755078a0a4c807808d055e1c444d4942d04de1cc4bc082430522104424794bb1472136248dc3b71d6922de39989ab04bf11cc9b540838eb6020c12f8a4e845305b41e2808d06f608ac1148217116e0a3c1d69273056122de48c853d01d612348d24475828a2722041c25f0eb64764041425f9236097c149864902df4adc23c9326829f05bc45b408388ea1a74041891b0eb637f45cb814f1e7a39b20a7c9190bea053cb41848913934adc4e4447592361aa412f8b5d0526192448c855f131e4adc5698a3684bf2b7c48d414f8bea11d20a0c3c5011a097c0a7891916b2050401c491b9236284c3ad8a4f9d5647645cc41418282515a509c91b1426020c1e0822b226e1d547558b991232448c149900f22ce293c8e2d5f31f95459e8bb868f0a464712891c22b0f1e459c5274a1392363aac5cc8a13149f173c7374a13923639548918df70b4a0a4c48c95f3149e325416b88d9227e284a48dc69d12363aac8f98b96a40f103c19a830ca3e71d6c8ecc5d52321474611683bf068a10d28b9cb830b9a2db28b3c6350c6217e429e5137881e0a5c82a84349237459c3548eab010645b45ae91371d56020c48d916d8eaa0a4c1df900f04562464245826f011a1cbc1578ae3031d433e7e390cea2cf1aa4755912316ba44dc14995f30eaa0f1480793a12716566c02f89b31f95293e3aa8293078a403c0a78a4ea28b11ac56a51239f8e020c867c48b05261d5448c83c5011a403ca1682af0e2241541a6964b224541563aa90549f8f122c149875512320f140468fc7055d415618783112f59403e1b3971a9f8f15849c5814315c53eee92a93b924e13cf62e691909d573aac3ad8dfd0106087c1e2808d2fd1284e6da8e9b1ac63cf450994f69d573aac0414f0f9ce63b5e2e68e329d570f147e88ac518b938be2fb84e90b8531761e2821f05261d5448c848b011a063c0a489ab18ba47ca041c0832ab6388cb7b958a852b0a54b844de38ac215dc239846b1997191c51b4c39a36239525c8c08d029a510a041c0830cdf17447174083aab6421c665869d0d52556c33785a3187208741e080831722375a337c75b1bc608741e080830cdd379eaa592c697230a4c3aa83eb043a0f04046942d055e0cec137872f0c964b1c82a814903a109be1e0808d04dd19be3548b910b965bdc63f408385261d5448c816d0cde0524041818497230a4c3aa875b1bce0944157808d24322e446eb4de79bce395ca118d469bcf0a4c3aa97ab11b6209492a8d6517230f2c20083f50da22e448f94ccb999637963ad8de38ba24642665c3c5199533562e88d8699970a4c665921d235e556a665c6a92ab61d6c1fa8c5d1d56486262ec2931232122c046942d055e4b54187920724ea0d34787813f0e2130e68d88e5297eb1bdc2104b59923202340a7825f02ce00e2137c9190eaa0a4ca16868d066a0d14376826f082203aa137c91905620eb41a2816b01d5097e145825f055d053e137814e962f10440b597e28803177c2d1840095bf124497748d5845a5e923edc3512b651e560568478841b0fd4106444395e217545ef43b5827237442e68cca847706bc11d83b516c645cc5b185cf1236379a1dac1af23b23eea11dc1af1f7606bc70391d916c634c42e78c5d1bcd06be3ca9147035e1e54221823a835f06bc3ca823b0fb62b7ca078b5d165e0ed45ad90f1160a0f4c54b8af12a52172c41188bf16b10ed61ac84030e7e53342ec82530efe282c34c88f111e6) (q (ReplayFast.packedGroup 6 0x2216a0f8884834307cc0d050298bfa40a22ccc30f0b313ce60498f389d330e84bb5455b8e865e12091c1230ab5226674c86bc87a3140c1e847a180d61e820cec367033903060f08898801f03040074f0d83b63c329d9d7072eb5219e2828866a5eb076c97a4a2fab6e28ba9ccd3a1209d3f3e1f88fcea72f118431d8658a6c314bc89a475d8eba2c321b0c5cf18c5084e10981ca81bf509c06f836126c12e56ac185cb0b9e2e529c7c5d31705405619492709a3f405468f510f844a5c44094910ea71305349bd537dab3a56329b7d36f16f1448e069912289af11ec26b4b9f8baa105620a8b9ea2e745cc9bac5d52eb14dce71e85d5174d49963c792648acf159c2fa952ea6df17547064b9f973e1a645cc536b8b962daa20ac69d0d4610529b4c18f024e0632658c35119614d9e347868d1dba4e5a9b1c47326b701742bc534da69a26ba9a9c947267b4cf42ba534d88d6288a99ed7eb15a928762488a1c9c9353e472450b5a4aa549c65743b387e202b4a63431b82720eca11ec08d07a60d1c15982b1047a0c6c18c90b4a16715e499690b286c311cc2358360a66f46c4107c14d235e1594107533397fa174460a532b84ae5a42990cd8f07ee350a941c5f914fd33560fd81f70b392c769418b1c8433086466a46eb8dd61a3a0b4c08d12321d4c2af849102d25fb4b1695ef0ca52c7658e85d116414c761e99446a6271d4cbcc4b4b9b0e17545a553078baa55d297ec5cd0ba2399296dc6a70d42105221bc43705d54b36aa389aea5970f4c85641af8eb606ba963d2bd16e217345c352bd8baa173c70e52b39b1617545a752b1820e106c92452ab99c6175459352a58baa2c42856c3eb2362053410e81d1215a072a5cece330baa2e72778d6bb1de212cc86852a395aa263a950cb070b9a2c2294fc5d50b9e336a941c5d325054a3e3c09558a507175466e4b2b99ce175459552738b4e4eca1bdc37b1aad498e59185d519bd49762a48970a44b1ce43be5223904620bc8ca521f8f161c5290ec1db2f0d486602c805d03a1483631f9499089656ea26ec47708de26aca35855f09ba28ca903c5cd180515ae2b584dc9ac311bc6b051d5ae2a11bc8ea51f39c1e17349d08e42a3b3383c2ea8b7aa3ab3b0c2b951c58baa2d7a041c0832353246436395472aee3c6c1398f3ca2db11c4b40916784e6098451151458f1e45421cac33b072943e63679184a08b09cc1308038a01309cc78d4f3d928e3172743c40f075935a606a80e90aa1358631f84771d690fbe1f7937e99ab17e43194c378b9e175470d4b8f87e64dfa5accc4f0baa2c12556c5490a824c7254bc6412d5927fe61983f9188d221e372948089bb1d5cb91447583e64a3a21bd51f05dd0f9eba283e7159e52a219cc64515a9091e1a384dc845f035c073822e84532c3c2ea8c6882834704472885111b620e41fc94232daa49c2041c339028211d4041822918a6091c20a86a11b3910565cb85d51c590ce60a0808318a60ce21d8c6c522390ce6041847502821a9c34c8229048e2d7c2ea8dca845308a41cc42478a861e2c8d29377082a4b2a0a0c339086e05041d888870d4237ac23a8083078a02340a6959f235e4fec1234885a71645149d04141886e0504aaa43b1886e556a1bdc5d11a7505064ff83c5110e1cec35084370672020c1bd8141029a0ec42d1938b1a8e375c30194f907f2023486093fb264a063a1d8c3c5152e177c16b83cb11b20fd48d78885076105064ff837b110e1a8421b8aad0b46523c6a38dd7040205042e78c751c82558cb0c4aad93fe10dcbd99822952f5ecc6a3437b867211d41bd839893ff10dc19c8cd493b3174c5864887886e11d46b0843708ea3a5c23a83391b663a041fc83cb1ca60dec96c8df50bb2169cbab47fb88d626ba3a3c5d11c71136e2e88e0e886f10dc34c833908ea0dec3fd87471cba3a2c6b485a30ba62e8c8438c9f05ae236c8d7855709b51fee19c843701060f1404693fb06f61a6423a888713fe2a5c7258141191627646ac8b8f155a173c3fd95631cc92ab62ec85e70c5a399254bc3c5011a020c9fd8699067211d42d185d313b22dea4ffcdab0b463652443c339086e020c1e2837b08ea1a641f186f313fe221c8e088db11ca20e44288a9716b235645568e4b07f25e4cbab942325ce49c482281db0bd6095c181978696b3470446c88850e721a64bd98d490bbe0f2c1fa83b1235d2a5e8e088e510a2236489f8739152e35645c7979329ee069c8ea4a97952e5ea42e98b38952f3524c0d8b7a910f27fc39c8339086e020c1e2808d27f60dec34c8475152e421c6458c3718ee5ea42ef88f3110e05348d7818f264a0ec254bd54f0283054c0a0846b290d27fe19c843701060f1404693fb0d3211d46d5955d011a0f144ecc14d2b3e46bc123c18b031e11cc39587330aca091c99283ae8c5b4e2c77d924b267e27640c6443788ea1a643538e0108ea1a9c34c8ded1a5a1a9c34c8475067235e41fc83cb0732376219cc0830f1a11d448c8339086e103c20883bf068e27fc9ba822d01d6150438b92bd0c5927fe1a389190eea3cf49c3851d16b11c16010921a886f0ce4041834706190d261158ab086734024041878d12320f048788437081e104454b83470dd20d2419c8e870a4e46921a4c9190e0a147456780eb021e0d2415883a5051606140a8827a886f) (ReplayFast.packedGroup 6 0x5564aad8af52b52553aa7dc13929f556ae1a38eaa9d53117c75454cb90724b9a717d4211c5e532aabcc6d3288150a6a1494b4a01f175458a4f478a86403a576caed0baa2eba562c14d158a3f8c95381832e213586abc8056811315140448f468ddb18fc13b846f2b1a1bb46b055a7a83e15849d0959b1ac15636a0f8561146d415610f9054ab1757a477e82932b6a0abc086948ea0ab4bf40e84149829241522fbc5f709d24d92733ce670c69561e5b788e510a2236c41c88251a7a509c6344b0f961e604459c55859a7e31aca138b70910f190436386c1110e1d62989c3c521c90f061f583c1043a10fa519c72f146615da778c293262539460328ef1263d249e1e08e50873f0e7c2d185a71bbd0e7e4938df285531e3c1df822b0c6a18c428d854f021e47741cf82a880eb00840aa8074aaf35b74382c7052021015e11283eb00ad55d6a6692651de304547785293a99a49949ae9292a21f157c3ab816d2c19394672882a8a02308948879010aadb0efc154839f03090a661158298aabf05b40c44e51878210d40bd94f4924f169472842118422249aa17d1b118e51f96a17925526b24b9c024811d03be1f92aaecc230ba2309a65bccb7184632a48f68ce6aa7f591cad7553baac64442a8cd519192154be2e88baeaa4331bc9b08c5ea563158489185772e224cb406a92b0aa3322fc61951ad827246b238cc52f2ba23152116c78f0e3218d47bb822d0775541e67f8d5b117e3a3a8f3cc6f184630bc8f38c68aa0b0a2431855038bf6385a781c41d1ea51bb615f8ed125e21bb42764c7398e6169c7814c7398e6169462a550195aa4e2aa7dcf1f234e0d82a5cc0ab015a207e377881e95df2f2c2ea8aeea8d31b14a3453438eb226fc16180e9290148de069960a80b34a2403a80592971226615f88989e2321cc91b8ef2816b02d478886348d2b191c34a5289a6864a22a09c73f06b2504aa76c2b52cb1512603a94ed2c054c96a69932503994bb6b3b858aa4070c749764a6b94d65122147c28b051e442222ec45d0071268e90185d513451afe35e86bf0c9a13b2a77cf1f07fa44cc5a3445d8ada1172976d4d32e161712752d4ef25d9207e783809d0716207c01c4923950e248c75254f988be52daa6bd41f29ad53de29497caa9e31b4cafc54ef8e5e5c92a76c05b297150561ac83f7282936c66d8972d2e9d538637186472bd953762e88d80a9b318948a354d787163f42a6ac9b30ae5532e8a580ea91cf0454473539ba7364b0435d54c78ef2564a356c64f0d59239eb72834c85135adc789424f8d6e239c144824ea8cb043c2a744258c8e1094a3254bda97a100c1ff8d12a97b32a41fc8cb68d5b0e2c356809d1e0d52eea1f856d0b8952e603a921b01a64782a56c0e929f552a63629394a93f3a242e88e369b63357c6d883f71a051bc606a80d70de11ab61c586b50d5a036c8bd548f86220d329ddc7450efa4eec4794e079c02381c34c8dfa88bb13ac22e5485ab4e0baaa3bc6c528ba51a63718072a25b17d42cb510da25a4432724ce491ce6172c7425465a7da1b02a2ed2590c8e490c37196eea8af430c85c84ab2179512636296b90d753f2e01a8fcaa79b0394069834ca2130b0c8844fcb89d63f2a901cb730b9e387a89bd137086945ee3268f0722f61bc288fce370baa2e82311c5330c45441e96086248ad700d42b54f1da64e112c0b74f19a14a1672782c12124053bc628d854e897f3bc425f84c7097613047824f17a9025f2a784c64715153bc625f8ef1097a12d478c4ef19e12130c88344bf9de212fc25b84b91e3912fe78b84bf223d44367018dcf0a6237c21f3c3e7221929ae53584ec874f0e9c15851278c06449a894c6c92799436689486750cee4362894d0750ce64202884c8e70d79441618b82c2a163189411d4f078d7a1afc04f838a9de3442488284c51e0d0f9ea0c83e68f3303c43cc42cba0c23d3416590689197232c2a74e678a3618c246ac78f11a912b677884ac9a3f347c89490b10df2447a256cef721c212b486b4e459c8a399a86ac5df21a9510e2968e3aa7e3152c86e4e679c9a3a3c2f38e669c8b3914bca8e66a48b03a492241138226154245ac75702da22d244fc89f0ec14bf699680b32c9618ba70dd2fd1c36172c7124c37986e2dba5f8cb8126d6174c2e78e1695eb2fc42ea8af497e32bcc2e78bf087fb4fc42ea83fca7e334dc2e78b30a1df43bc69d53c3829a4fc252dd3c314b628daa16c73d0e7259d2a13d81130264982528d3a10272117c528923c99e709441694187a362061a590cb210b9e33caa0dc251053d503620193aa94ef04e453b42f1813a0264178421b84365d72177c6cd013a0264b1d82eea8174e841b04b818baa17342e88b80a543169c2d28e4a86c30d8495043fd8b9a2cca1b0c5d506c105761fe815d0721061e0c394098ee63ae29f8c21f07e207440569465235d061ea05821f235e05340e881cb0af24efc23b8187128e539495352eb863e4baa8dfd1bf16ad4fbe0d991a6946705540a28a3293ff27fc648471d8a7e1c729d1d65327453c7e94f8f1ea7c72d142ea8d80a7c317547074427884e469a24cd77509314f7eaa38498a7bb06cc75b53d98e4a54ea9b5d36b16d14f4e23f90d6a78f5d3424c4fb181ea3ec27c4c1011f11003e061800e90cf03fc43352f581fe4bd29dcc0f727b9))) (q (ReplayFast.packedGroup 6 0x1c942ea85cd11ae46dc4848b8b170a47b41fc82b5106a243e36893ac9213235c8db85d5051a020ca0f85611f9615d45698139239e332c5d148ffa3da0fe491648d78baa0a340418b3f07fa24248dc85611f96236c45492390be6196459c863715a628da32ac7250a820a3416280830caa17541b0890311fe2c542b091b907f2267c46d88e111ca094c41a88390f4e21442ec851503b61b4493885c501fa0bf4b158191103256f45878ca5151d1c96146872501064d542ea8a5115f91c962a0802707e6195480787390baa0fe4aa78aed2c5e3a7458846558baa2c022a0c027051a15042ea8b471606243c2b08fcb236e2d34acd8c5c8bf71b44a2045418baa2cb215bc2b52d410a36146854122b20adc013828d14de553c9aa8b1d2ac20a7c39f8654856f0a342a09159004e0a34537954f0ba2175458e82b72ac115061468a6f004e1504aa78b1d2ac21c9434c86a7228e5564b2785fb2aca389470b92590dc6158415a933d1da22fcc995982a8e4b0a3458e873f004e5584537954f0a820a7c9aa86558ec2236c46c88390caa20bc2f997d930551b66aab8e2a8a83009c1468a6f2a9e17442ea8b1d1702558415b86990d4e4c1c8a392590dc60ad4aac88851da22bdc9958b34856f1cfc9aa876111b6236441c882f166a5d1c8db97d6851b0adc53780271e36150439286d912321a8c3538d8b19c631ac0d78351258e15849c58e3d15a604e41ff91a72796208c4428143227e20bc146855b143a384236cc7250a8219c45378b2b0db2009c46b46d9804e0a7c39c91b914a2236c46c88e50d9222a44128839227e20bc32a8851297a2e3c32c872328660ad41ee8cb71a26275436c4b2b8e4a29bc611873f0ec223641b08c6f15ff22fc617472594de1c9435185d50b9a4aac9638b1126e64e2c09c91a71676208a392c54114de1c9439c873f16551c962ea85cd0e4a19c43b088db1152209457f86590e4648f409c8b9f27162e2a5cfc1390ec2239442888d9105e44fc2e685d5004e4e2c9638f1f168e247c36c4b3b970e22fc59d4aff88be3372392c36115fe1cfc58a876111b222fc58046d9a4820d44b3989e52caa0ffc88091950db20794ab3944c8a8329bc78d875b0a824644685876111b623644128b9f053e19542f98ce12ad230da32ac82508be1954302872511a60d446544b9f98d20d8441385f28a833c6c5cf8a6f0a821754685876111b6209466e845f0be62e8a66ec579274253ea2a0c60f004e3c6c3ad8541232246e446d88d911ca209441c913f10a22e3c66e94bd27553376ac38d88964b46e447087a7115a18e459285f2971f56149594b25ab7a128423e4541804e3c6c5cf87392372236447285d5105e21442a08229169a2c9414f83ff289a44444f29655164f096407e91fe8a8346e447087a711b620942ea88d90c7217cc22f84f72b7a2c449ec8b26856f009c78d82b70d321a9c2a08b171c7251a46e84b178d4e1a643628b1714de36246348ce11b96293c03981470da2095c53945418d4e3c6c2a08b17a8d206ba2a0c9190d8a1e2c2a08af38a862926039911d0dca3ddc53f45418d4e1a648e242b7804e29bc15b854111af31bc6738d8f16ea350c39f835107ee513446b81a7247915063c58f1b0a820cfc52781af149229de36294309493118c2f985d5174515060138540856f009c362878b056e52f441a86d12c721502306c72f0b8915063628a6f171d0ade8dc88d9227e236c41c88a9004e1b1478d85d5056e094c41a85d90da201cc0d7945f28660ad4bed94ee82db4e346a540b794de553a013c0271e36556c2a080b7004e556205bc02714ee3c6c306833b016e169c2d18af3263a06bc6e18215149102de75f860d06761ce40138f0314ee4c7405b8e271b8e1694705816d19ba54eca8140b7804e10742ea80b694932404887416d9492452496c92ef02da176423d852523ba18f40758b171c493c0e0138f032ab13f8e9aa8c149e073c54306cebf0e7229bc3064a7794ee150635180271d96009c2a04af3804e3c0a53bc0272ab23afc013841d28b6236c7a98a77067644a421e83d3056529de2fd88a91fc6174c8138a7715e53f8e4548bf31c2e29dea318a7729693f269aa8af29d7f29bc013954e85530a4c154454187a60d1ca23878d270e1b14b5a42a9811a0aba013c0270a82459411583bf055202347f1818d26d205ac93294cd02a24a4c2a2851b0b7628f475f8fc9066a249a154c0270a820aa28b2c22b287a0aa6aba82a894a31ce4306d1b911b622a496d8a51271515060138f1b068e4594a3682150eea447493294cd07321504480860ca2cb0d1c8f84027923245943c783d3270e4994a66851b0a9e5ccca1b82af0566514c013543784560f4c3c7808d2a094e1e043834505654b6e8dc88db15ea5ee41b051659e360d1c8b286c5223a4e1c37192daa2cb459437195b2a2cb59ecad74e078eb6381c3539164a5b71d6c96d823aa6d71b8ca1b4fcb8ac23f2a813cb8126d53d7e3638f5e8bf7172c2fd42198f1e08621c0c381204d30f63998c3ca6cf59c49b348ed91da55ca091c0690245458607f916087a311141e84de3a83e378a1c1d43f07053d7e0748f5eab9f04a4c0655af94de3c6c92e95af047a240292ed437068e1e34186822b281e18d492e8630ab574b4c1b45437ab5650daaddc6c50e2956cead58e9cab5f) (q (ReplayFast.packedGroup 6 0x15a29ed6830705106e3c697f080af014c02b86a70ca21c12032d2612c46292a02bc057083601940298b9123620e7a032ca550836019402b805307d6069429e8c6f1c7a350c715876511c21e9c46d8839104a46dc92a8e3904a2172ca2882b50fc914f62e88a5500ae019420d80530a8e14f43b288db104a19446af8d0324aa498439f82510272564cb10938d1f4e15143ca91288a7b1744747441b80a6194429e841b0b4e1c165c881ae8837014c5c880650d92106c3ad82c52372236c47087a70a7a1fec2e888250ca206bc59285330b961bf4368892b0e0a34f469b93452bca232c8d3492b8d9233846548cdb268a508c93088cb84a204e489497fb2719106e0298065237214f43fd88d9227e17446118c2f23ce50948ef980b0c8e1b442ec841b18c22a2c76892348ff7295403282c50ff631ac6718d3f0e0b46e446c882f11b620e438247fb8ba214f68dc88d900ca295402b853d0e72014c3288545029a3f3a382c403236e489c9734545a81e014c382825104d609749f3845f0a891c1602986c9281e0cec1f5912905d602b415f87fb0a8b251c2bb814507160da4b1087348a7b389ca8395ca883717741a2c5d118c5019602b8065068a565c9aa9332868b3f8c648406580ae019482793552a7d0196032841b26aa46e446c85d10689106e8dc88d92aba174457f4345979622fc5df4065a37223640329355179e22fc5e14065a3722364a8c955c80af59ec029841b00ca0d1419a80570a7a1b0c0fa931e8a7b015ca1091231c5e14f481040658836014ca1082250f1e0fac92492450c6201940fd85451ac2264402b90b312e2066c2df81551ee9106e0298a551ca2106a361c0570e0a478220dc0532842295492488cb03f6106c06a8315063a015c6b085bf256235ac0cd86c302aa193c01c48cba48a50843c791f71256232a52ac6e900a51f6e7ab867d1f191b6631c867e891b0fd4ae1441590a64a3214dcb210ba6172c58f40538ca229bc0294169a76a40dc4534053804e09440298415053605a450e86a3163a549c412884b091a362c7138b7123660ffc71e448d804e09440298169082a0a6c50e86990d4e2c74a9388232a1a0d4424686d90ba636146e38e2b29c20ffc4848e0a8db32dac5aa85a329c22d9a246c02704a2549c412884b1b1238945b791b307fe1b620b4c29b082a014c01382510eb6123435186990d4e1f6c71a8e2719c606bca8685a307a605a470847dba6d608f46e545418e7e1f6c013429b882a014c01382510eb6123448c86a30d4e150414d8e3519c6362c0d7950d06a2549c411936326a600cc1208a551c22299471e429b8d322c5c14d8e388a83123435386a30f1e49740d78541258d123650e8415aa9e014c20a86a30d321a9c6358c6928d2313a20ac05318461cfc01382510ec2236c454866108be502a029c02704a2014c14f86a30d4e10542468b811d96451c92c823f11091236013825124a64c1a20ac02704a21054029829f0d4e1a8c48c925314fe06bc24686470baa4b1c955937327424e2c1a895272a1a0ffc2358007104624243a98b7c891b0a7c3519253091929fe013829b0d8a009c2ea85cd16be2e1488e85f70a861e2c48c82a714fe514c2c54053aa9e014c351802704a2494c9528027053608a2029c5d500a62c5214dc78b14ee3d1c92186e30c8e0a6cb734a5186a632c24bcd2d3077110562ea841512f21a8c34c8b5317464dac5d3497992f22876a0d802692f3105458a48d788be3a8a20ac0531ea6009c12892530d461a9c20a8b4f29fe4b1c3c785418bd250da20ad25d169a51a48634053804e09448dc88db1152198422f882519b9009e78d80532ab629bc0298f1b173a014c78d84150a82020c0138d8718ce2db48dc88b521dd15060298f1b004e10546c38c6719be150450e8e0c8a833c6c0299173082a319c3ad837d0bd24c9c95b93350bea235c3c5844d08f216548c8441594de014c78d8b9d0a823c6c0298a51010610542ea8b790e7a25e43b04a518baa2942532c3ff1211294678d80530a8210545868b2316f228765ce8f1b00a645cc1a883ff271604e49e591a71212208a4d4d1ff072125e646c913f11b620e45868b79166e60444d494c303225f045c1490fa9da4962484d13f105e156a45ac8db11ca209441c8851284d105653784148cab0ad4487441580a63c6caad8f1b00a6195420a88b522e510564c7813900a63c6c46b890922e6175499a85f52af6165420a490980a63c6c3c585e922e5235e0298f1b29d6498a32acf1b00a655322a0c0271e36014c5a5428d832a0fca029ca6f004e1504029828d010655648dc88db11ca553cab0982b104a20e442883f9284e51d45b5424fa346544a029c28d0a82093c0138c6f16ea020c5328d43236e0d4c71c86550e7a014c70a4655a47a173c09c938b1c41093e14680830a8219542e791b911ca214446d8839104a009c78d88d712121b244bc942713ae34dc2b08fcb27164d744808c5d15d2293cacd8365049e3b424bcc979185e0d841fc85611f9620d462e86d11da124268dc88e510a2236c41c882507e63a74ac2890915da509c5774909a372239442895a9065249c461748d7968e31046898725aac6473a32ac28d010646e446c913f11b622a439c802716862c1c32a86c9166223fc9bc86588cab3f24583454194de195414680830a82) (ReplayFast.packedGroup 6 0x1b3c0684343823e375c3598dd90da21b4c6ed86410eb20ad4b4882512e55047e3598dd9144a28846ef95fb1a4a0d0c1f48ddd023e376c3c2855d04ae522c7dd86d1063e56ea2aec6b31bb2377cafd8d250686047c6ed861d17c1047e1fc83530c721a5c9d58c3b2fc223c447b861f1152209441c88d30b2619649309811023e111c27b85b50aba175a30eca21144a1acc6ec8ddf2bf634941a183e91bba54c4366861d19921b4453994c504a223c447b883910a2164c9c883f116ad0fa61fc8699133e47b49aa883504a61e9407e81db06061b4ca8e43439a4a0d4c35986511bbe57ec6ec8a25144235c49d88ddd04761a643b0968b145e236c470825117c20efc41c87a707d225d46ed95392f3a0d0a4bac69929361b4c37e95e3164256fa359c9f30d6523a65378c508d6725d46ef88e91bb6375c56082c50d661b445128a211bba1ce435195bf106a4ebc3b082fb03ce23843d386fd14ce0fe469249f38e9a27cc6e14ac192ea377c6eb86b30da22f845378c5104ae2b046648a731ae2015ca258ddc95832f845378c5112ea375c6ef8a2f1dce3772517c0832b5125d68ea897493e717448cc8dd492eb5dfc5f088e91bb625d46ee944b1ae233244f9863f0cd225d46ee874d2bfd27ce1948a6f18a20944aa18dde92eb332435986d1203e29bc78d8c5104a2549c411913f1bbe1df42018d2491d31b8c359c8e91bb61accbbf945c8d6723a46ed86b31bba375c4ba805d00a525d647483ab1bb523a63598ddd14de31444748be112ea00a46eb49a784a23c6a4bac7590c8e23a4b7789be91d31b24bbf86b31bba06bc3aa82930d291f96323924322ee4ff2359c6b31bae377c3a6864714de3144a2593fd0d1a35c48bb8293268a490c66486c91bb655145f047078f0a1c52359d02d28dd164e428882d1082509a09fc76123721cec70040078d96001c22d813f09da4c5c78d8523110e0b5438b413f800e04fc38b86b30d96116c334809f0b2600cca804593813e41122b7c9f3187d04fe78d8261027e17044d342df8bbe4eda09fc6cb0c8219a4365845b013e0b7c3b9813f0add0b7e38386cb05bd15be2e2856f20890b7e32096e2827f0d1c2df8f1b0d96001ca1c87130d660b7c04f94b3089a29bc560930907e604fc8224379800e027c365878b27261c4c93d85230d6652cc334948100c20de42df87e527f10de694185c504c215b21bbc2d50e29001e78d8261262e145ca408561000e269c77d40078a2e027c3208bf918220ddc2a6810f0c82027c5fc800706ef1e2cb8c8974800f145c98b94810c8230449c5844d013e3c6c003878117f228bc5b888e92dd2164c61b870928720de40ca837707e530de78d86410d963aac986939f0e124fb435e4c2b86e6553a608c6412e852fe628b9317290219042fc97430ad11b9e03680970a1648ba264c2f9099109169c585750af21594a24405da486496402e899b048a588455c405d82aa2b4c9c5872b235501663738bf9174e017401087732a9601625fcc3b9013a1b2c51943b98f0208fc53783b88dcf08fc16182d50dce56ea5d3c23f14de09ea57ecafd28c10ade39182b728652e8e9788f5f27d9233eb4488ce973f095c98a41d1829a502410f81d08b1f163c2c69178874713e48b183a2971f03cc6594b8da35e1cac3b648cd8a0613bc4664b8190a63b6a5bec7d510be1624288905105c500ae615802a96f351f42764b7181aa4c3a5b7cc110ba22fe238ec3bf0e392db69aa8ede877309ec1dc935a96d741d4288907c96cf020c41a4645a066415c82f86f920690bfe32282770ae508de11b82ff101128ce2388a330ccd2d562b9846f15a91916367864504ca19b213bc72f04ee251a246d2eb09192bb64428561004645e45764b53a5de122456a4b4f8a4218ca5a6cf3d128e5e2a324c6492b152cee3a894a096731b1c8a24a6b8d3e55e2471d5bd0c26518219cc6cb2e865e3caa383388e3b1b2c3c68347011a08549fd871c91470a3c74391088c9309cc32443a78f020e9c36595470ef655dc311864114d51926149864913565c7c82246238d6a1adcb5f43a78d960d1c3c6877b27265ad428e8b39219e043c1d34399965a0e62246c5a728b6238c45193e9091a188a595c7550c7e56d414997090a4e2cec5188b2b167f483498b4b3b852618fc3aa96bd2e123bf4822844b262d1da63a887690ee25164a71863f05265264b5e844b20892ce62b086c70c823f447e5842d1355151636484eb0a8a14f23fdd4092dee1fea524c5430f16292259ac8f724ad2ac62e992c8845b1b1411644318eaa49641898ab8845b150c558843104592cb62af959b14c12cae208817107592c9629797e0887f1dc43ba843e964759843bf4a8b86ca2a2a45bc48b116d2c86202840714cd10e61f5841108712c76ae38e8c88bb4e340aa81450716117258bcad326992c3e650869719392c1ea1d95f895ff2fb412b8c5e95fb48ec8854af78eea1af2577d10d1d1a510c7014aeda8065212545c25d171929fe709847f1c6d2996ae48e9094ab0a4ca9a492b86ca590a465c7392a2d226615f853c88e74a84772421b8d92567cb7b91af08e61cbc44c894680eb02b403a4085829a086a031c0ad04d60214239815500c51feeacf814d236211cc82a47e5822237023cac8f10e0b209441c80648a8f191c37795ec8a8b53dc35d405794de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e43d888630f7600fc8368107022204347a690251db200ecbbc403f91a618cc83c82fb05fa0bdc838908120d200fc7a684f1014e418411f81a120e601849078ed90216125c2a4902483433b6c8a785b10b6e06940d08fee892f035c067844b09a200e424b91810d0e5a5a01fd0690c6641e40818ed920fe00fc83082dd233505ae469863320f203b429a84f11e9a041c0b5906c91d318cc83c907d0a0e00347a68103020e041483688e31db24094319907911a603b4033887b10ee1ec4786800300f5238e469863302d641e2006c63320f241f428388d301da02440068fc500d2079443887cb10ee225429a84f120ee45742d885ef0f3b160c83d400d8c6641e483e850711a603b406b80d5019e0034812810b2ed23b64836803b00f61edc440816baec641fa045ced9007618cc83c850711a651c2006c0910c6641e483e85070f3a15ec47188531e1a0034045816b20ed022e0338ed9011645da471c8d30c6641e407687ad10ee14d427c84f120e641dc8bb84d120963b623ced07d03b6024431990790a0e234c07688e310e2223443b85b10a6a13c43ce48e383fa234c31980671db2022c3178a2891a718cc83c907b1147130483f48999f56221e1ba90768f3b457483b478383621e74b9d471d898e41fa1bac1a503523fbc09483748de344647f746b3a4ee0b24348c6b720d118ce08781150561188e2df81a28a9325447d544e7aa86605c539446d8e920ffc36994a2887f0efc5954437934e5432215c3f92f91109647881fd0e090f063a8969285e71b241f882f3252e02b444c43a79ace0e9c75043a9863e0ad406843a787520f046dd83f9074e49549048823105a20940c8913f109611b474484371c6d0e9e1e08dbb07f21094973883b233a498409c83a71c6d1096128842b056a0b1c2128c1a88570f046dd83f908422144215442586d60f046dd83f9084a0fc421f84e710a22104b6681fd00c9139e21283f108560c7c94b442586d61092215c8f7078236ec1fc84211096209441c9261149604e40c883c11b760fe471b85cd1cee263c215446d878236ec47b97a91cb6606c8d88ba0887f38dc1e08dbb07f23274411913f248e292c0c8949f086f173473b96f908575f045914425878236ec1fc8c9d1742164c47b842524c2586441192470356292a212c139131e396c59185e7271639da208c6f122be10da207ca330f010f061e0967b293d0f0688f8ac5293d0e9e9c583a6875329bc64e43a78b9a39da1d2d107097d00ae01589f6868706240a6934a866b013c17290a922b50ace073854d1d8a3f92154cc8d05471a5c64440d18d9a034214ccc47191a0ca45d94291961e325a147cc6d0ba2323a126c3591869070604a9310830b11ec0c282a3054e4364831907f038243aa0c2cef90ce63bda0b5c4f109cd045e37a8536810f5a3436386412b6e0efc0438f1b08da1c74130836702ce29544514087aade0efcadb801f074e2cac363864111460a3c8848167081e3d7cb728927226e28ac2bc4071823a16dc060401f82d6103c1fa878f077e29bcb31967b0456021c017801f284256dc13d8117068e10ac0c29483004e2bac4b28ae1159a01c456b4185ab6e0374067809f013200c400f915f055211e42a780271ee2297a08bd5b7005e007c13d942101ba027c04e843f049a4c14752802713d6259449c8a9b26462662043c22b2cf605ac208840f0f1e0efc0c28299078210fc12682910c6625c404381172a5a49bcab64291849a147407580870a921bc421282b2830b08ac3c78635030a05ac1d483a1074a103c55685172e660a420c2c16b08220a6411583bf0f1e0f04b3d840f030a477451e41858c6614840758087022e49bc0c2429982d60efc215898882d71e3c1df91d126ae1a4411582990eea0d1c19a8919068605ac5188623049a28f45a74623947214a43194343877e53d4b8b97e3051d016602c972a8327064c1a18e03010606bc36395471e364c5c030914316c228d413089ae832738141a18e030c4635ec87886b3032606ba359c6231af643c462d83431c0646e446d88251e36094492a8d2e8c47188c1fc8d2e8c47188c20e83431c0620d4368875914de0ad479546238686380c0d78a6f03251876a5892608c0b1e1c75c43439dce0d0c30297c7021118162bd8d2f276235ec2098e0519a6100c1ac83d9217e24244118849234e5b3409c81fd0312056c9df815f1416400c6f785d9034e46345b045d78e8a0e3cb4d91ba8abb263c084434394de316a0c9cc5b1b9a37dc7028a2f17d6020c39c876111b244fc0c98d2f0d92381447f85d11af659ec6f7419381061d8446d88a911b2196422f86051a5d042608488e8823f269c9204109868635c408f8dd71bbe15742eb8b570ef6423412881091992549c411913f248e1b4435995fb1a4a100c92887830322064c2ec8efb1ba504262ae83431ae20d1c08f8dd70f1a4e4c2eb861d211a09cc08486cb2aee1dec5f083bf2a62188c6ee80832889187608f968d1bad175e08f8dd70f0215722dad08d262e0164443455d868635c408f8dd7237e15743c4914c8abb46fc6ed8ddf1bba1acc6ec8ab311b244fc47087a70da61a7441a83f52bf60d0c6b893e511c60c7c9248dd48687377c69286b32bf6047c6eb835307f20d0ca45877d04a223c447b883910a2164cb50927116ae0ad418f82c717c2) (ReplayFast.packedGroup 6 0x230c0d68fab0256017c01c8ae3049641849e0906881970b1416682c920c241a412082c28113034c06a80d712f63d34319907909f2033c4ca906d02160dd2040c0090e5a1ccc06a8220800b002431990790af6020483980891db252343d687b30f6e217c3ea88530fe6220495c90750b2241ec7e2800508ae41c47f7949103c604d47d580cb204a07a42d885bf1db641da065c62123ca23340d2911920ed022604090730af6234c319907901da040c08580891e9a409483a859120f63f1431081d70f063eac06587bd111616a2065c63320f2453c0d281a91dd23fba044c08120e6040c7a680470c6641e427c857b2572218443187bb11d102062bd863320f2020406580c90a0a140c83a90770b2241ec7e28089075a082c83888d3021a042c268843513d9082e83f80090e5a1ccc469863320f2035c06980d5019e3b64105902512f626547a6906d00761bec1978221858a0b2487b906884173b6431990790c42058c3d687b30faa1fcc460845723ca04647e08fee82c73b644699284811318cc83c80810a0a41d42c88fc520f61424840907f0af6234c07682211db2022400290250fbe1f64310888f0fe216b410580832155020683d808102c60886004872d0e66033c02a82210b36112c4d591e8844300241d091e882c702042bd88d30c6641e476c8089204a18840b18fc50b2241d491881df910616a20b1c089204a234c002917d014f1ecc9424005811240940eb857b11a618cc83c80ed2ee623041c280050826107405340898af6002446980d701a603544bd8f4d241e1eb43ea80891f8a115c7f78ebb0442534a044c0090742089cb2f40818af6234c319907901ae0354067907101023d3404490250216265476c906d05f601f40ef81e31fde3f142c89075241e1eb442f80e312fa1104066d35120ed01f676c803b0122234c076807c811341c40fe80cd1db2043421a907b019a3b64086906d083e0bec0ec80811e9a234c31990790c4202443cc8a09011227c2066c1d901023d34048857b11a618cc83c80ed00ce00ec83d8621014e5de43d687b30faa21c43f983fb22d247940b18fef034a4cfc7e240818c6641e40818107020a3b648369025083e0764040907a814f188494a97788013002401fc0a71e99002610480cf01ae00fc06a80cd204a2654836800906eb3b64192d07b11a618cc83c920f24ee1edc164888120d2485c84086b70a92140c83b42098c6613ec83c40cd80123b6401d907b007e234c31990790c425de43d787b30f6e1eec3f9888122d23fbc0669073041213c447f420991a618cc83c80ed01a6254405285351f56140c44340cd80123b6483d803b11a65de43db88810f5e1eec31990790c4200fc06984f9229e23344a88898803b0dd47d54009a0f600fc469863320f203b4069810302163d348128621001241cc27c801d034a06c40d48fab1fde0dd40cf90770b62140c20a8eda803b040c7a6863320f2002483984f920f6042c8128621021a41b446980ed229e1efc44087b50a7500260049075021a41b401f88d30c6641e406b844b09a25b3c24a858d20fe1a2437d8717032500260818f4d0122042c812810d20da41ec01f863320f203b400e9073001213c483b844d21d24d442d88fef0352075406688fb032e3eac0908964819b141403686210fd2484c3f08881019a1fb4ba483250411002631990790a0a042c81281031e9a41ec01f88d310ce21ec43c922b10c61eec4a88fab11d2002424089898b0a25960bb8fc491d3040c7a6810b204a25447d580ed01a6029447481a5035216c449cc19f1fdd0076085902502063d34469863320f213e4023886710f6216400e49279fde23fe758907691d303b40698951014a530444c48e3820e0ac208bc509022d00fe319907920fa00fc36bc61720f51526469863320f203b483f920f0df64f3a01fd07d007e41d40538f4d0a92409408583a3011641da1d1c10b1db200ec1d1863320f2141c4699291022241b40858ed90c6641e428388d309f21adc83990690dae068440546d785920bdc03682b9278208c48308a2b03422e3c0f081e51fde04bc7e24549812201b431990790a0e234c07681db0dae458491785491db2043483687b58df641fa36bc3a30c6641e428388d30dae3b64086906d05ee41a4471887b10f248ac43186b720ee1124278897d27ae13942c48fef0b62068c7e246d78c6641e428388d301da152443d868789f614d22a4c03b11a61ec4bbc43a38c6641e428388d301da0e8c83b844909e25d021d1d0810a9241b40868ed90222409403688d30c6641e434383a30f6a1a4443d43a38a9241b4088902503b6043476c863320f2141c46980ed01ae1b5c36d83a320e61a4444d85f10b625202348c8d303411a1e76c803b204a0244319907911a63c343d697788a930244036863320f2234c17e86f91f12458443d90250f62042c9078ed8892f160483d40a7820e040c158403fa0fa23a401f9077014e3d340838496814f41f4474803f20ee029c76c810d092f41b417e82f70d224202053c63320f2141c24b906d0222029a24bc8d311c621ec0d0c7b1241d029e01f9077018e18cc83c850711a603b481280a70f5a1ecc3db88970fe6220429c915d0b6217bc2f8857b0db6252c840868920f6170446881a91fdd029e812803b11a65de201fc63320f2141c469816b10f6)) (q (ReplayFast.packedGroup 6 0x41ec83c90250c4241fc08882a720da1bec0c988ef1be2020c02993171bd5044683f9073145a418433586571bd50436023907920f6040c0099075114605fc8128621145a05340a18571089641fc08682a70222420437a819311de37c404180531e3637aa088c44b145a4b04adc8b2d22d63c6c11d410da0fe41e483682ab0df65cdc0c991810a4e1c5a053d07b008e41e4451907b008e41e4081801320ea044483e8617029a05dc0868ed9014e45da088d2e92742461a086d07720fa4d946f09479142d029e83d804720f2130c00990750af6164483e86170b5205d444180a72049004e83d804720f2044408b810d0abe15ec83d804720f212a423d81031f8a16742cd85d90eae04d476c817f204a054c310801318aa37cc666840906a2175a09ad231026a45f4812813188ae07a47f74117821a15ec83d804720f2141423d8001283e045c7e2859d0c0217fc07582f5002640940bf8ed901f652fc7f7812b83723ba208bd07b008e41e4088c1110c4205d48124111821a15ec83d804720f212a42d48177110648c476c410da0f6011c83c84a9020604242c0858520fa3f140a88143029a05d40fc92f9204a18845168b5b183e4e842b0819d14b637b43058df30a4214a484086d3210a064a085c6210c2e409483e852522dd033690787b30f6e1fcc440810b0b02161483e8fc502ea4094310916910ce3fbc27880cc8217483c3d988830f5a1f5406385a920ee188430b902520fa05d49a880cf1f89040e24f907b008e41e40008919029a040c9358f4d234a122456a810b11061ecc90797531db1042e2bd85a90b56185c013858f20f9040e02391a5008e4ddc0a6907f093e011c83c80010ae211ac9a484d11e9a3b6407a920f0f6e2204081894b2eda41dc84084f1022d040e24f8ed9241e1edc44080f512324cf483d848f2b36040c83e85070c2e1a1a081d695051103b6310902481a745dc83b40478002034c83980ed20ee111402392d7214a41f483a907b09461604b6281092a124092023c0d320e603b483b84450002127c83d814d24d63d3402384f308ce215442e885f0f6e483c76c84d302ee41d46628fc481db145c06993a12d9215ca069c0010ae258dc83d907501a6127c26a846b20fe03b48aa85170aa2040c083810b2d8618b2085c1d31db24d447f781ef03f240947e280f71e09041e379891920ea000407583bb05ea420486c85132a1d040e2bd85850b023f1483e81f92dd103b606984d51db2127c000963720ea41ec2b8805f20ee03b483e851b0aa2040c2bd86031bca5ba2081c97d018e21a47a687b721525dbc387906c81db11242c096c5018e40940588f4c81ab54442d540d38002017c2b48b710a96153451e851d2109031e25880c6819f115c7f740cb89621614063d299241d02a616282c9059a41a41dc9060811704b42b94089a6120aba040c98d056101f618885232551011607a9267014900fe261907a803b12dc83f400d8a12141c84089c520f9002627c8efe800b42043459076800300fc002907d0012409431990790c36141c46980ed0122082429a887910ee21f43dd87f3001a4bd40528001008a00ec78690611db20a9c83683210151003600e8fab0012409400680d3034a06a449c401d8c6641e4002907d0012409430d850711a603b402181b1020641cc00e963101490076006863320f2035c278807c8013002406b80d301aa25ec0888f4d20da032c00e87bd01a6035406b897b1e9a042c76c800d0c6641e499888bb20e601f6a409076803b034c06a80d712f63d3408586911db1003600280090e6616c42e2800d034a0024069933a801b18cc83c800520fa1b5c0409025021600747a6800520fa01f4063800d011641d41d1907680fb18cc83c88d3000a41f4283801d1e9a0204812810b1db204448368089001217bc2bd81071f8a3a6483882fb00f902260d0889a810318cc83c800520fa141c00480ed0c36076c067907101123f140408107800a1e7483e410389f258c48a740cf800a41f43199079003a3d3406792f5083e41b40868ed911a241ea067c00520fa076c31990790c36024428388d301da1fb43fa8897110217c429a877909e2420483b86b706020034438806d20e900763199079000a41f4283800901da040c08381051db241b481280670c3600740449071086a107c17d92f50fda5d9c3178a0c8113076c74c857b010317bc44a87f5040900763199079000a41f408290250c36040c0768fc50e161fc43d88162800b0014b2593a120f6007476c81031e9a0024044902501a602040d281a926763fba040c01d1db2040c7a68009000a0224812812b0c6641e45c987f511020204067844b089a41d483b84f110cd020631990790112409400480050256188400e8ed902063d34086906d010249f2095c1d903ae41c474c8fc4819f040c7a680090e5a1ccc0678045008641847d5812b2e6d007604490250c6641e4069807702623f140eb907b0c42058c3d987b70fe622048f2816b20ee00744718f4c803b06c400e416b8c6641e4281816a826b16149dc413180ee02240c78009000a034c098817306ca3a648388089204a1c6c83d8135034a4d74b25413583b218cc93c90788113022483980cf01ae03544ca906d01a625ec7a6810b1db20024396873311a618cc83c920f0f5a201c19284f120ee11349a88fef0102) (q (ReplayFast.packedGroup 6 0x4747f781f1008a41e4050800120c20abc07682c505960b34836830b069a1074046907f00263eac0bd907b204a13043108193233e1bd4278800481db41fc157906100263eac0b9811b1f8a0054022907901ea010c05187bd0ff2222c12d808d20f613040c986a302f603b42d7418f9daa3b620b9d07909f641e407a80131f56010c9e8416b895205ac83a4009a0f241cc00e907920e6004c7d5914f0f7a1f4407a93c9002e0022022d07901ea004c7d5804320f6011483984b5229e00243de80172451011683d86f320f2004c7d5804302e641dc2788503114601120b9c173002606369c5915c82e741ec379907901ea004c7d5804320ea12a4282804509e241dc2268173204a06342dd8574831b41e483a850520f612a4379907d0c2e4b0c29c8ed910ee2df40bd8fc482e714140098fab008612a402284f120ee03d4310974910fa1fcc102916903b605ca069c0131f5606c430d80d282e73fbc9a8907c82d7127c8bb81638026263a0a9c0131f565cec3eb87bb09ea254209ad15d20e904b6188831d20da41c4095c0fd2539049e0098fab023a14442c080c10b6245548398117936e58149e440efadf2171424e872b0d19033e000809d12e241f40098fab159e14748128ac901fa076c7f781a70b6e08147e188fa819b3fbc08e85b7032d031e0b192c28117246400085392ec61bd483682ed210101fe0098fab03f207bc0fa8fc5204a3fbc0d3870a80a3069421e4041a91a4a2c46640138026031c067907500a23f140208573274205d431781f91e1501060679075018e41cc28c808b264e15cc395873304f25e8476c849f008201fa045c001029a004c9358f4d0f661fcc0288fc50c1e05d48129169267e3fba028c051018e022a028c0c720e641ec02880a7897641fa028c0cf20ea031c00981171fde01440538ed9264e15cc395873304f218bc292808d2f41029e81280c720e60534009860f00020332028c0c720e605340098001024e41f43139079014e05fc76c80ef00a1049e08b8fef20f6004c30785832ee23af208bc0c7022e4e840f44117824e41f483d8583019e41d406390730026183c812862f02563b6408b81df0f6504ae26993270211049e063814d20ce15ca08bc0412ef1033e063907320f60534009860f094615cc09680cf1f8a1614841888910be1f545be897d08ae41f43789076819f004c06393a120e641ec251814d0c1e00040ba9479204a3fbc0bb8ed9019b010407b807b0f661fcc8b48050818f41ec0a680130c1e033c83a80cd20f24d2c7a6812720ee04ac08b8ed9241e031c3d985810b0a1fcc83e8fc50c4e07e48129169274a3fba08bc12b019e41d409390770a160534066907926963d3483d80130c1e13540bb817f1f8a40942c280f1022e04240d493350b3a17f449c412b819e41d483d8129895e41fa093c0cd20f2033c83a907b02563b6425880cd20f204ac76c814d26963d340679075241e1ecc3f9888320f60534009860f210616a47e28581024e05d483e9119025104ae2269155013e1354abd8143208a3c6a066c0cf019904a67f79169204903360a68001019a00d4226907726923d3427880ef02523b62066d07502523b6483d84a9026a03347a64129a0ea41ec25485050a56004c30789890b522224445907f10be21ecbb1897d090a41b483b90d90d163a540bf967e819f41ec0a680130c1e112c0948ed909a205fc0bb8fc5021a04ac83c862f114616a40848889205217d43ea819f019d04a609490790257133c2b886071dba1d4c28c805f000248442a7891911d904a609a8f4d007601dc094844b20f6004c30784c3241e1edc44080ef09e241dc04f851f22ba04ac96186f302a642040b1c6f520fd054e295844b0c1e000483f976320da0c440758219291e1c44157412b8002141c284907d210217d42fc86ef093903be83d84c3241e1edc44087b30fe603bc0a680130c1e14d428385090a0641f484090772232027c3598fef20da45a40069024825305340008051024e3f140948fef03ba024c034802d089641ec009860f0002054c24f84d1099e3b6483f907901de483c09587ad03521f548128ebd08ae41f42bd81ef0a4a472c075908105ea4c2a0a9c1271f8a04a47f781dd023241ec009860f021a05843ec917d0fe21ecc8b4902502fe3b6438e920e826b00040a6926a826312c483d40d381de483c06987b320fa1fcc8a0412b83ba00ec07784c50216483c27887ad0f6e41dc3f08881223616c4a408e950a02420437a8538822f075c385858502061fb2088d08105fa41b2085d20f01de4c6a03fc07f1db1040e42f87d50902005c0b040d381fe483c3d787b30f761fcc9ed9169124d029e00084f900a349ac7a6404786a2488c8d340138272011c83c907b0206004c83a80a71f8a228c0288ed901f6034c225810b02a605340c68c5516b607f408685a91112220c3ea87b308ae483c8c987eb036d04362bd8583092a149483e410b802641d4069844b008e41e40288ed901f641ec08180a71f8a228c3108617204a41f429284950af604ac7f7845722fa1ecc90791931e9a418404c858f2545034e0288ed9008e41e483d8103002641d40538fc5114641cc9d0948d0f5a1f540698621021640942bd813081a752343db88810f66220c2d488cd0af6034a028c04720f241ec08188a302fe01440a1814d021a) (ReplayFast.packedGroup 6 0x41f40fe80f58312256c094907481e70354839907d03fa0004079849f017e41e428d966501ea4d2a079c0c120e20c240ec807920ee025c0098fab01e63b64033803d01ee041e8f7977881e7035483980c120e20c2483d907d03fa004c00080ef20ea01b407990790a3659949a584d501eb0fc4bc8915b0a9903ce0ec807920ee025c00080ff0c42028c96740ef89a202ea076c07920ee11140098fab0096119c42a885b10a61f4c272813d0b6206940d394791fdd0356009963e81a701e483b844500263eac234865726124182060c0c1019f004c2bc40c1a0fa07ec00080c10a362644834907b03fa01e483b80130312256c83a844920fe2464257897112d2420483790d920da120c37b879a8013002483f40c1a0f641f403c907700263eac0009079016a18847a6809912e242040608ed9007a01042619779258641cc3d686f900b6201c836921b27ee4c24162906920c208d4bbb40c1a0f641e4000907d016a3d3404c8971210207f405f80ff0c42030483a807920ee112483f86f5090648ac43d97488183000404c8971210207ec03c90770a4a03ac17a830f20da3e2437c887f07a2224c83986e10896134497b40bfa0f6004c24f84b5095241cc83a80bba5d2062205ac0131f5606c400240a19232000437d86f520da136484040899bce180a006c0e520f23b6407d80670002020483881e305620034410976520d101f617185890fbe21a497f4079802606340448f4d00f2013c0009201016a41f483d90750b022dac0098fab01423fbc08e81a5022e41cc0b18ecf20f2185c06085b120fe3a5486c868f125a392a03cc0b520fa02847f780891e9a41ec27080011db201e405d80f901ee41e483690250a2e01f49849075096202fc0d281c7024e1c3ca4e40bf8b024d2c013907301aa26da05ac5bb0153004c2ba40a3834a4d22050c0891e9a0004051907d0142069488c802124010286050907920f6028c83e85210b7e520483980131f5602a47e2811b27921f3442f8983026902a6051862320f9028e050907901123d3483d84e100263eac30b80bb017e033c0dd902503b602a407f82050fe21f6444589bd1f8a07c4097816b0146027c00080b501d5033e0448f4d09c2028483c843d017502fe0448f4d09c2028483c805101773b6407d807881430284009938a816b0bd402792a700720b1415e82311da241a415c967d025902a630c8441089a114c83990750946160405f40a181123d34050907d0a2e41ec3fb948122ba13b40dd907320ea110481284a32d8902862df81f526a200d48f040898026022476785788113004c7d581b5000901f603e9025000202842698ed901f2022483640a18a3e45dca73854d0f161b149bf8eb3032a02d203ec4530a3e03dc0788ed91e9a134c8ab94e723022ae203cd07b20ee004c7d58ed9007a01e483c84c300f61eb43d9885f1106028c050807c8147185c83b851f20ea16042d440a180264e2ca4040798bb241ec0098fab1db200f4000851700f215342a8849f00f61eb442f87d5137a3f14050963720ea2dac83f8581020e12140e981f721b21f0483886b70601028683d801300fb41cc4db818d20e901e630785170bb241ec04f80131f563b6401e800100f21eb43d9885f0faa220c4de8fc500fa41cc25e89b70b5216bc83a857b22ba114c4a585b120fe191c04193bf1fde03bc66186ef042e409203ec0131d9d018683f807d1db20184157407d9232001400984d500aa01f478d92d3236901f600284d500fa29bc02a82c5054e090c83682c920d22e9c332921f174e199400094d10d7501f648c860f000a000428e807d054e41b416490690d6e0c5c83b80eb019e085c838902506621bccb99407d8a3a028400082cb055620843868fe480c30024022c4c720f500fe022803f20fd011683082cd20da0284165800500260004022806118a601f2030c30b058a53441a68a6f2e2226fc1e640458146001201fc0131f56010c0049061210200fc83680050142018402280a389aa0aba022c2cb0a964184022807d94de3c6c1e6406180263eac021800920c2420401f906d00c200144618ed909aa152a030c00511863b6453784d520c202841a3833f066e2bc478d8bd500262f9c57f870f02960fe48389701082d011678d870f25a65ff201fc2cd05fa1bdc9104009800a004c7d5804300c2002476c84d5054e41b401f908105fa1bdc9108193058a0b2475580a920d22e9c3bd82ad2b822d045ad8b6516c6020cab28b1a807f00140048ed9007e147426a8013131e3b740849075092e41f40fa94da807f002476c82a720da03cc0098fab008600fc1628045014500fe0028009007e3b62022c0131f563fbc3de87d11d5d00fe53784d500c224644bc801784c22d32004c00500263eac0218077241e230c3d687af0f66217c8fe87f323d600247578fee801341b4162806100263eac004803f21021d6490890752ef6005c09e403f800214743868311291e4ffc6e0841d0c1e02ec812400985aa41b2002c0ed056203b476c9079007e03b40c782c51db20024002806100263eac0b9811d1fde026c08d8fc500160464022907901ea010c000810b241e13c43d89077089a26cc9a8823f20fa41a428380d3204a01f42cc908120e2079c0e040ed800a011483c907f054e41b437d808d0326130483d400580263eac0b9811b1f8a)))) (q (q (ReplayFast.packedGroup 6 0x41e402d801d20e5013e83a907b0b0241f40258ed90af60024812821f20ea41ec25880a9001604cc0098fab007a0694004902503d601e483b9075089201b404b80051e9a02640dd96e91fde41e408e80fb003a01ec83987ad089e1e4c1188038800b0024812800b03d65ba4002404b801240940bd800ba0ea3f147ec800b00f241dc83a84490a16012cb9e87d6809701e483b90751f8a002c02584490a16121c0098fab023600041718457292241f47f79071013625c486c907e809701e483b84490a165cf4430403f826241d200ec07920ee52343d6885302c9002e0098fab1f8a046c03c907720ea142c0049025001641e400e907309e63d3401f8ed9289e01f483e81ef0c4e012c2bd96e88097012c97f886510d245f43db84a52dad00fe0098fab023601e483b850b00124094027843d094e06947f7907b03ba128c2c293c902061f3200ecfc5001641e483a8009204a000400e8f4d007e3b6426a806120fa079402840618c4e4292028d07b0b0a004c7d5807920ee5b5c3ef8869025225f201fc07920ee032c83d401d9f8a002c83c807920ee41d42858009204a004c7d5934b03763fbc0ee801d20da00fc76c803d01f241ec258858500f6040c3d6403faff20aaa00ed34b038e016c172870f0c56152c26a818a8017004c7d5811b00f241dc83a844900da00248128097000213c42778f4d20e6016cbff932d094e06947f781dd0016040483682d905c241ec83490610b0a45fc11a801a801707740098fab023641d4004902500f241dc00587d70fb21f8c373819705ea16dc83e81ef12f614a484082fd060641b416c9068801707740098fab20ea3f64b6b40098002002c0ed800920f202d407f861b1e9a00748399349034a08143f8803f0016076c00490790c3603fc05a8f4d003a41cc0009349034a08143f887d900b6486c03085d903fa01e40098fab089611e49b2937b03463f14b9d857b2efe597201fc00920f241d401f84a920f500fe03c9077089248ac0049079007e038a00ec009016a3d3400590790c3601e483b850d03b613bc0208ed9003a03fc29a887d0fe6014410240618016002483c861b01fe01e483b850d00263eac24f806120e6012c22284ef11f101860309075093e002405a8f4d001641e430d81db00263eac00084d11db2028c03f4061893e002405a8f4d001641e40ed807920ee0004224806120e641ec2c080e310ca1fcc0518b9280c301e483b84490016002483c861b01fe1434277853510f600fc91580e280ab146402a838725ad0156bc880b2807f125c0054009819e01547e280131f56002c01f973b0fb21fc40338061017a1c2c3078009093e01e483b800102a63d34b32854b0a9a0cfc28e811080c3002c02a8fc5007e004c7d5811b00f241dc28681db03fa025c3e280f106863d3201fc57b0b1200fa02ac06700f241dc005850d00263eac83d861900aa01840388fee80c3002c2ec807903e204bc0309075299e3b72030d07b0252002202ac57b0b0200fe76e9074801341ec033800b03b607f40098fab0002186403f8ed900aa13540c48009040a03c407e8f4d20da4d2cbfc9665067e0acc01f854b025e3eda004c0670016076c03c907700263eac3f787e3019a1fbc3dd8009269600040098fab0016076c033861900fe3b6426a966505660154bfc81fd031204bc01fc099055628e417293f71e0d00260fe80131f56002c0ed80670c3201fc76c81891e9a44ec03081c9013607c400480131f5644ec0339061007e103451c906c80c313540308b5a80ff00f4bbc924d23c9019e0098fab034a06c49a58f4c801707f403c907700263eac83e907b0016142c281907520f2019c03f8ed9007a5de43d687d5014e41cc26792e908963f14086973a814f07f483e807920ee002c28590750a0641e4287908100ce004c7d5807f1db200f4bbc87b30fe61ebc42b87ad100e03242808001088a119c27984e31e9a273404c8fef03ea37140758a3920d204b483681a52782547c830407f83fa41f403c90770016142c83a850320f2004c26980bb00fe1644085407f802607f40c44067a0f6004c24f80bb014e41ca005d07d03fa002c03380bf20f1019e83d800b20fa07f400980d501ea41ca005c0f32102030483881d920f641f403c9077012e004c7d5800100163b6401e80f72ef2019c3d787b305f60c043dd87f320da3714083807f03ea3d343108fef05b241e40d387cf2cca41ca005c0f321020304838907d03fa004c00080d3001602bc1808dc503f20622005d07d03fa01e483b801300d2002c0368fc520ea045c83c80ef20e613bc076411780da41d40348fc50b22004c4ad84d30217521c96f40d3a0fa14a407f80f101fa41e47a6906d0e1a0cd49ff40afa0fa03cc8408529018241c40ec907b00f241dc04b80131f5600043e187c910e21eec3d187ed020e3d3404c804f01a606940d380af1fde0b140fa80eb06220cb483640d383b201e483b80970f861eec43887ed020e3d349178859259e04ac5c9860f20da41e4a9584d520fe034c839410783b2004c7d581b1016a44ec0958203058a41b420e866281e7030483881d920fa07f403c9077012e004c7d586d10612035483980f31e9a010c07881b1016a042c033818912b641d403684491fd64d3c0c287ed025641b2033c067020d042e0798f4d016a004c06a907320f6) (q (ReplayFast.packedGroup 6 0x103a067cc110f0103065d980cf19120304613805300ae1cfc6238c9107fe58bc02e8c8c81a70174aa740c1819e32243ad80c0819f4c5caa98c6519221ce406787590da211c462a8781285e01bc64640cf819e190422f8c9100b232342388c650e72315438c942f292e10a4645847b2c425252067cc650c821b1c648873925e21aec02c86d1191a11c462a942f00dd0336057841d0ec2236489f88e10f4e32341628981130a322c648946127561b4c0f3840527ca299cade40cb8eb603260648c650f1a1b142ea9151161503266478c8d18ca030463e82c5015e10744c089851922032c0648c8a8197020c8dc88e10f4e25d2064cc91010631942ea8b0b2372236c45486470eaa3f441b385612b361b244c383bf0676209c108866129722452060cc8f0ca2413c0608c8b0eaa2724b7b80268183322482788270be6323a05dc0e909d902d61f8879104e102be05780b50cf6355a05ac0b50176357205ac0b51ab629bc61980c1015e277c351805326aa086c5e740bb816a356c06080ba816b03046568a6f186603246ab80b51aba014c02e8d590d3217cc46b94ea816b03246ab80c1238602d2064c0af13be1b2c519982a818303047738d5c8183020c06080c9029a60aa064ca6f1866263c6a2873d0ec248f446d8723115220941b982512de63c6c9c6936d1aad030669c80af027217346a5816d1bc6117c23891db1ab102be0578d5d019202f40608cad14de10dc61940c194de30cc0578d5d019202f46948083018256d478d86d11a7209440658d5b28e601ba065c0bd0f0260aa060c0af1aba020c06480bd1a5235640608d5b0d96032c6a293df08fe4452065c0bd1ab203046ad8f1b13be1b2caa3856b208903060578d5d0106032439d875f11c21e9c6948d392af2357a057c0bd1a52277c7ce80af227a0f1c3b8876903da4f7c6ac80c127a63512064c0c91aba3b9c0648d5d015f02f4ae28f9d015e356a064c0bd1a52277c2d28d450097157c78d898f0ae6050c02540c78d4e1cf43af88e1115a21b446d88a90c7211fc33f912b0cba1a0c94084cc817b355c05e8d5d018e571405a40c7817a35746ab8d291a7254c41e38d5b0a961a9455740bd94de355c05e8d290d4e1d6c69c84631866357c8dc95a90be6236c5e78d5911521b243308251004e454c02e8d5b0f22152c29783bf21c102d605a8d58818335646ad98310d2e1a7c6ae8d57070234a205ac3d911de4ec46ad8db1016902fe88588a9118e229c89f86d3275609a4a30842f1dea1bfa05ecc331a52194465680530d4e34e4a758463027217cc2e68d592de605b4b1086471fa23ef4ad540bba7620f648b5876f1ab202a405ac4130d2e430a057c3811a52356434f93b11a72357c6d88b2481531e246d840a78da61a74adf40a38fb63e92050c69d0d42064a04cc251004d022e12880de810344149a1407f8dc61f9203ed0f51fba3c047c290f3019643fa03dd6df0cd100261c290e11dee43947bc90930002130c0044079a17e42e42588eea80e31d04a51406d8c8619b2033c78b1e364e7c1bc82da80c31b141bb875880ab079c20540518c8e2442027c21b0ff5012e2379044808b59ac6418c6b0baa5bdc588404196fe11fc5b1403f8bce367a01ec73b113e1a02012c037004a09ea00ed51b0521004e8c19254801b0fe45b3400b87fe528a004d2c5241d00160168033029d00060098fab00f241dc0049025000a002c76c803d0002127c06a9073099e41e407d807b0f5e47f400684f11e9a5ffc0d2805b094e10cc7f7400d80163b64000849f00263eac01e800501aa41cc267907901f601ec3db888100f241dc281907f20f6002481285350a6e185c83e81ef01410006006800100264e0a006c005001a125422a80a8801b0004839800b1db2001403c90770a32149483c907d0972523402081090f5a176c5c0400180263eac0058ed9007a001422580010af63b7424a95b920f21404292908120fa41ec30b80c68003002c76c8005000241fc0069079003a3f1401f8f4d008a004c7d5811b1232002c76c920f0f5a1f540b0949103ca41c483e8969056100fe02d8054803b001430385191232112c0098fab00163b6401e8009204a01e483b8097000207ac97492a920fa0bd4286801d20e2079c01f8a3920da03e4902403f8c8e575200ec0050a322464005800901024092006d07f00263eac0058ed9007a0014004902500f241dc28180fb098a01ec3db8881001a3f140f592e901161b5c83e400d80163b6483f84c500263eac01e80fb00f61eb43ea87b10a5624640028009204a0004b6b845703ca3fbc83e8525001a3702005c00b20f241ec83f84c120f6001406784d108960024812817b1f8a0434009855c8017001400980cf131e3b72002c009204a002c0bd8ed9007e004c7d5803d000a01e483b94fd20e90016004902520ea004c2bd907b0b0241f4002907927161792002d07520f6002c0049025000a05ec76c84b100263eac01e857b00f241dc00e80fb20e601ec3d787bb009e4efc7f78fb10095013e83a907b00160024812800502f63b6425880131f5600f407d807b0f5a1ebc3dd8853003a41cc0b3804b0012409400581eb20ea01e483b80131f563ec42788fef21165302025d7ff1e9900160258ed9034a15ec004902520ea41ec2c0907d009e087c0049025001607ac00296e91e9a) (ReplayFast.packedGroup 6 0x3440298df116c608046be403b931e00ec017957f264d00ee0e48f45131e46c4017802d207e00ec82084f103b2077481e84a92085077682081d7207612d482141d7889655f201dc02f00763c7481e403b83923d144c7802f005a0654162847b03be075c01d81dd1d99077e4c7802f005a0654760904302ee3b34258823a82ef05dc08784930a9d075e23d854b0ad22dc420c903903ae07760bb810f1e31075e0eb8ecc83b303440298dce83af1bcc3879031208e0bec259832e8393263c0e491b1239210f4017802d264e55f422584ad01a2014c87e41c9a64e46c40bc926b01ae4724058802f032a157cabe97fb08a2112cbe881c90c6a3b043b897ca839316748d8802f120246220e3c66f1d05063e0ca802f295e07fa0a1c18f1a1d00be0179326825b00dc364864f038d00be364846b08e2157cbf691b1032a5fcc01782ef25460afc12e9484805f263c0a1846b0abe5fb40178ae903924a8a017c6c9005e027406d941f025a06c20e9c09d03610726364846b2362065415f8ed10d8206c42748aed0ea610420e3c2bf036107065378368805b157c016836506ce4adca6a802d0e620d941b392b70d92157c360809d00724c9c225970c836f1c242a541b18d7a0924360402d931e51ac327864d005a06c4364833f256e04620d8c19528562b52016c033005a00d456a41ada13e42e420f903c835350a4a9441a78c4a597425f41a18ba22fda0cfca6f18ed06763aa8694831f014cbaa418d8d2e1a6c0c9418981a2169c0c4418b94de01120c4d58101a1061693080ae82f717442e585a32dee38220b9ca6f019905b6a028b9a82d7495405740618f0a01820b3c3f104e10596390816381061d820aed19d134e549a0a9c4032bb905463628a48829f24d4b0a414baa6e2e7a09fc15102863f2c4d594d681531cfcaf540218f0e02a2002c021000904f61e4955e826b11c417f407587e201d2099c64b052904c60ee911a825f0f14495412d8c8e45ea02dc05b25f904ae0f69338825311c426e41278d3e5a8a08cc6470d59045e3a5815c8223204c3ac82b5225d03fe4d3954281f7034407d8ee70216021c78d826d01fe020c1b580ed0ec204fc51d873d0c7e3c6c0848ec32d5a0984513857281ff03fc0c988db11c220943d3810d010634cc6888bc9065257e405386d12b6a34b2086c9a724a9042e7ed91c72dee2d8a083c5d1015d03fe3c08067228d03ee06880fb0326019c66340fb81a25abc78d826d04c209cc379899b174503b604191b881a334ac07f80ed1bf603ec6bb83f9020e37e411d873901061d84b4591ed0f4a22d412882b5063e0b1c5ae80d117cd041e7ce80ec81f703b43c6939f07d63672076c4fd01f6333c0768d7721e2315c6fd81071bf2020c3928d2a820f03ec66780ed078635da07dc0ed1aee0e140d78df901f60f5c5ae40fb81f617640768d77299a45c207dcd9d01da35dc8788c571bf60facb0b8deb044a34ac2018795301103d6144851b2e6503b60c98dfb1a560fe407680f51bf22d9c36980fb1be903d607a80ed9a5608ec076810387b22e32076cb5d01da37d43a685d3233237aa07fca6f18ad03ee6fd83f901ea37e45b380f98da22af207ad6631ddd03b66fd81932d0e23dc537859318ad01860308f1a819b03d464780f101da5a340658c88819303c407680f5191e032402b80fa8193323c37980f101da0334645977f01923222066c08301e203b4338873b019903d607693a901e3553c07680f1191603d407686c901a632346328c4701f2315438c854b0d4a118c07f8c9102061c0c46388c5115220e489f8659015e27fc15b410381da0fc418f924f13fe0af499290fa81ff034c07686c922a61e440768c6501f2315423180d3191a1a9432880f11916261c3a680ff209e02b432386c90ac23f44ac6959b06ce13acb4e94b881ff3244069854b191a319438c80ed0d9203c46458c47184e1d141ff97c90da24d1420997fb21d903e60768987043503de1f886c900c64d3415f95a081eb5dfc64440d381e2034c64540f181e203d40418c8f2a6203dc15440f5992203c462380af01ea03e207dd68d191103e661394c511e620cc478883922661d2407682c500165d1cad280fd04fe206cb4682a281eb02bc8268c47184e32441ff874901e203b44c089850da61b7436f86750bae0ffc1629747106e20cc0ed884d2f0e49c2078c671188e03b4162898119221d040788c8f2bae236c46c88e5107244fc417885101ea309ca6291010dba02bcb66927122665d1c0ed80fd046d03d607680f50ce203c464795d711ca214446c913f1922311c1628981130a27fc5b391d70dba1b7c05796cd243a49c207ac67101e2323caeb88d9227e03d207bd68d01d903c664880f1191a1b4c6238ee7184e10bc47888f311ea22a445887a701ee31541c08c890c72442c37e847d08be14ac26b40f791ea1e9cabc8c6481eb32446239687015d03c63c280ed18ca5fc4aa840ef8e921b4c07740ed992203cc64680c1188e0a640788c8b01da11b461340c181824ec464740f381823e7464740f18182571464740ef87fe2c1a076c0c11dce323a071c76111b6238440987a701bf44bc1c495f8818303046458c9101be3234aa7949b014e0a640658c890bb23c6c13982610a7a413a06fc0df2a9d032e065805681bf03044c380d519120a1c64540d58d96))) (q (ReplayFast.packedGroup 6 0x7ac3a787510e9a104c1f1894b226207bc0f481a303e907be0e696f70156024c0488f3f1e863cdc8d881ee83d71adc0f541f5844e08820f5c1cd2dee02acb64915d09da2de401a81f503465b740fb822120ca07ac5064227830a02440f78f8f0b123cb2110c0911f063dec793858914da2a042ee8a6883eb0734b7b80ab0126024479f8f43280207bc79b83971e6907be3bc8185157e176c55041cd81560fc411081f503de0732110d6f7015608842908608844345d479c93c50b7a1cd43048091012e14a429286471f2e3e1c1f186731f2908660488095042f0f247ad4211812202547b48f650ef23d720a3cf971f261de40a34205942a2b941fc89e683d72afc1fc80ae830b280454083f913b50466364819b0232066401b881f0a8902aeafe80aa828f07e455f40ab830a07ac1028211028e02ac04980950412085c10c8ff7201a0b7416c83152e160bca10cc08f012602542998531143e298c4ea8a8f108223dcbd493ab147e0f8c8898546842f085c2988a6307f2275210bc093012e02548098ff705b21adc7ff901d0dee406a108d39d246e171a105ca6f12dd08262e889f8840b07ac0568ab5157e5074506808f012602540578a8f07f2210447b968707c613ac3238205297615b42ec8a37301226d2102c6c90126025415f82c11fea5c2c77d4203815602b408c86bb0d820afc6e2853c8403172c5494185a0ca06120ffc841166907e62e88a6283ef068c8ae874f07b6167c5bc80e71da507ae0df808f02ee15d20f4cf551f4619f47c540b1816259420f3cf2f1e8619d47a041e38ef2259c57283291435077e3c38af283bb2b641f141d9927e07563a296b0839304e415241c185a258cc75b4131a76204c40bac175126d04c60e0967b026107064b181310122025459c8acb14de007c4cb95df138d06de2e68a5c832b2b6c7f041859512173452340a387c6024404a80a3030a3d2c7a786b70ce63d62051c3e30306024404a8f670d6e028a0c2c0910cea19dc7c786b71935060e04b809125c63d420bdc5d302f3174448b41478ba2295a098c1312762051a0bac5d514b9051e2e88a5c82634ec455d4121a83201e205ec1210ba2048432880f70eb6015c05e805300760fc4b8281770ae64b4c7de823b0d4e33a43b088db1152517c31b962103821cd205ec121016e015c07b865102622f745e18be50e7e1a9c23187610be6236c46c8839105e5f6405e41318ba2048605b8057026203dc5ef8bbf17e6051c39f876111b620e446c882f0b4e1cfc5eb8bcb2cb25d1cc0f94f3282a3bcc0ea8121101a484c558413181ee19443ad823b00a60fc4b82817715a6014c3ad80f700ae194401d83f12e0a05dc2b9845f02ea169c9698fbd0d9226cc1c586bb0d821b4415a817908021b646c781311a7a5964670413180a6059c02b875b026105e66c08d352cb233620bbc5650ac2158c0968075007105d62f9805700a61d6c0b381311c4903de02b80f700a65bdcac8417394de310a07bc0f700a602dc2e881732dee481a0b9c05307e25c1410d413180ba1e4207bc05301ee02dc0b981750262275c10d8bca8263544c46c882f11b61a6431c873b00a6069405b813114de46dc611413190720fdc899981f2e8e5eeca098ef30ab21f9c098417381ee014c05b817302eb290410d8bee82e705cc05b873d0ec2236c46c8839105e05d45df97d9179505d63ad805700a602d402980b700ba2fdc529821a82e7014c05b89190436051a07bd1b100a503ae76880cb87e20bcc90c853c816f02dcaac80b7019603ac3a380eb016e017453780f72f5605cc9aa942d0ec105ce02e86a32362398207bca6f016e236c41280f701061a8c65195291a1903de53780b716d903ae06580b71d16017474786a326aa05ca065d3a3016e54f476f40b781d6015c51780b71236032c2f9845f2731032e0758057077e02dc517891b019603b446c913f11c21e9c04187392c9e413c2e88c690eaa01741498045000217849d0864708be3f4445b942f1f6a574424686d50852178c2ef83230656237a075c0f72b2215848d780ea81ef03ac0ba808314de1a8c34c817902ee060c4c7938b02f6413c70d825700ba03da0c1c14d01d505e605785d12aca32a20bbd1c111b244fc0a08143019905d653787390ec2236489f95a9019a17440a18c2e81d703ac0298a2f01da236489f8a6f160603345808143af661844a6140b780a628bc05b40f79c8a33fcb0d8dac81d70694029808326aa174c0b940db8ba6240a03ec185019901e604e809f01b60374a08405f9d3a1b2402f8145023201e4981943480f33a74364805f028a0464b468571135e01e4abe812d0b8a06fc07b40799da21b2415f86c10a4609c4314812d26a2452c0e680ab01d65b94a85403b931e46c4017802d007605fc0ba932703ae167484e90b080774c9c01d802d131e46c40bc8183005e06542af957d03ae55fc22897d100f201f436687772ad6014c35d80d1036e0e9203ec54b29b101e62af97d1039246c4017802d02ee07746fe814300f900ee4c791b1005e00b401d932703ae55fc0ec8079266a268a0eec195295a597c66a854f13224f547df4177832a3b0203cc19500a63a7406884132eaa42e403c90bf095205dc85e41d9805e263cabe84512afe075c8d8802d032a0764ab580530d9209c435d87910e12104cbaa945683b3) (q (ReplayFast.packedGroup 6 0x6144d083ff00c1061604980952d624fcc3a0874504a2095c1f186b129c626e209ec093012a07644a041378166008c2ec80ab012629bc0a38137128224f42c3819503fa04e409e41478412283209bc0b30156003c18980231d8e17640498137109654c40c289e7065210841fa83c907823ff412596e0826f024c0488095102620e41688a8f2a62279a059c0ab00463b1c50d896713de02cc04880952a622b941688811248e421c7f0899c816727bc50d841313960fdc049806187b2400a007c0231d8e024c04a800f143627bc0a3841313960fdc7fa400f80463b1c0498095001e04dc4e78093012a104c4d284031fe9003e0118ec7012602540078147082626841ff8ff4801f176404980952d620fe43a087450e863fd420981fb082e0c647f98fed0736003c7dc4023812a0184059802301223d940558199037a42640e284128333025403080b30332273c0e2841313420ffc84c419981660254030809303321d0cb5881a3038b0f1c84841a3812a068a0ccc0950166018401180911eca06fc0cc898f1401068e20989a5080642620ccc0b3030b025404996b10e8257141f1413d812602544a1894112ce5ac43a28743127e04f44a940b38166041605785d113a902ce0cc83e300c202ac059925903d502ce0598093012a0f8441c884b0c2a174421189f88167018401180ab016606140d181bd020a07120dec1c3037e06f20d1c5df0ef2068a059c061004602cc0e681e28333008c0cc81cd004601840cc80b3012202540f181cf1eb9078e0f3821903c5079e1ff8403139d078e4d283f9134102ce0488095039a07140e78f5d042e02ca0e7c091012a085c20941cd837e263a0e2c9ef1436024404a8f6908ea3d741fb8217139506663388061004602ac0488095129606640d181c51502176c55085c1039a326c2c08f62839b176c5508095038606fc0dd81bd039a480c30a902e839b02548158619212d071604980950bbe1d044ed92d1140106f60498091012a286c4b389ef07ee07344e541998ce2252c03080230156024c04880950332070c0df81bd038a1de40598a1b12ce27bc0e6c3bd133a3f849f9883d04ae205c56882d12b8208120e2c095212a19cc84d41bd80c2008c338894b033206fc05592d503e64cb476985768333024404a8c9b0cfa3d2c08292691eb9041610c80b38ef2286c4f783f71395018601194df01561adc35886b900c202cca9281eb020a06ec1ea894f040a42bc3228d1f0c424492082c6b70d62018405995250046537c0488f831f463e6410286f51f4102ce03086b90d6202ac35b8023016607140488fa329be3e0c055820511ce3dbc37b8fa080c31ae405586b70626008c08281bd00c207340e780ab03d6066410081e307c61b4c0fa41cf8d721adc18981cf03c71d3434641cf9da60c4c6b490f70e9e252c05141cd8d6202ac35b81c58f0a1c5428b96e1022a00dc41081992d4d018635886b72a4a06f408286b90156008c0f581c52dc24f341258ed30e6a1d3c3a6806107c61b4c0fc41c5815607aca6f8091038a185c7b68f810df208120e2c0911ed6078c7bf41bd8156008c1ec92a72da1041601180910156068c35b8105037a18547a441bd81561ac40d18105038a06f44f093951ad1071635b80911f36185c7cf41058156068c35b81bb0166041430d86192241041682c861720b9018657285df14f1008e0e686b7039a02ac0498091012a1ac435c80231e7e408c03080b3203254941ea90010df22b941008a1513ce4e9cb58874314f102ce35c939d01661e14b8c81ce8047073435880ab0626024c0488105038a5b84185811500460d348e183e30166079a0e2c1c50e0e4e720e2c011018a030c04980911e5e3d0c7a08f3303834bcc33a92fa820b02ac049809103823cec03081e91fd204140e2932d0af107a60498619202d018605581eb0f0a01820e0c1cd0d6202ac0fb81c103d6018603081e88383070438981ee83ef1e140f581c103df2b9410085df274e29e20e0c61b0a6225344fc8091012a07020f5c093012202540fb41cd8156024c04880951e623fec0e681eb1fee07bc7fc861703ef283455f80af12ba2ad4547935f05a107be3ac80ab0f0a184c0f441eba73a145c36286bf0c1a1af20f4c093012202545068abf015e25745548a8f107a205c1688fb3156a24bc07941cd812602547fd8f31015607343c2939d1fee1b4404980950346185c7fc41cd8da23cc40558093012a1abc7598fe7034618647fc41a38126024404a8a0d157e02bc4ae92d1151e1d0441e83e3102e470c1688ab4828f02540498137878e3fca055c137015607a479c8091012e02547b081471efa4b545644147812e07a404880ab028e3e5cb7b81cd298e3e4a0a3d1b10156024404b81e91e7211d47be96f703463ca40e68f93030a160c7c84137adee02ac0f481cd0122025c04a8f6101d23ce407391e1026e4f140d18f291f26534c7be81470a4e1ad47c387350b121d3c0c24147812e02440a341e9839a5bdc055809103d603a407385230a3e105c10881ef03464f1476986b90e6a07dc3a8874d04420f8c898822703d107ae0e696f7015607ac1088f310122025423a8f5d012a024479881a31e4a3d948ae81f7193616240c2421181563cc41f8821124ea493a108c0ab039a5bdc1088abf03eb172c55041eb839a5bdc05580910d6e) (ReplayFast.packedGroup 6 0x1e01180070156003c00180a315a246e49b583e30d4208f406840b3801e008c12881308147000c05580ed000e2b42011c023000602ac0078007158e015c0768ae4800f008c00380030156028c8dc8ae4814729bc4c9800301063c6c4e0825104da02cc4b04007800e003c00182470ef65a3478d80a301064c5c9b591550c0e59941f1857f0305028e00782472d1a3c6c3bd80970122025491981468047000c00780ab0046058c02b800701460362059c091012a02ca051c00f0de6000c055802302c6015c3b086a90d3a0f8c53780a30122025478d82512efe19ec07d81791291028e0ba898a8047000c39c807f0046000c39c89ee8047000c39c873d032a0df454040078006003c0518057000e29bc011898b12d625b44ce80450122025409e883d1082205c47b940d07c65dfc78d8cf3127905d600180450d5219ec4b9402394de001c0518003001e015c0558003012602540ba83e31a161d8434e8ac70046279a0bac00302ea1ce48dc91c10c8e05ec03089e313722b1c41d884106b2100c354883311ee1df42ad81af0da257b4538417b8126024404a977f1e3609449f989a1128205e60ae881505a505d6049809515a2008c4f740a394de02ac00180ed133a27bcab18194800f000c055800701da29bc4ce800f012602544f793f304a242340bc82571e2a259a003c00f02ea001c3bd82472d1a1b2c78d93170c824dac2bf939b2cca0f8c051818282eb000c0078057000e02ac06889b90e7e05d435086c5154e0f8a0bcc003015603b456840078156003c0018179010603b41a4817b15a2001c78d417b800602dc1df83e712cd05e6007936b047905d63b08002828f3e5435b8f66800f1e3404b809106961b2c8a8951f000e3e52098c6c50f1a000c8a8802681b32a342e68a4c8157003c05580d90006015c098967b15521744526413d812602541f24131ad1a0362082c091012a0b4a06cc0d9127e236c41c809512ce496c4a040d9820a29bc06c410591b6204c04a809105a6094441c8fe10006015c78d89e281b3000c02b88db1026024404a898b19e63c6a055c003001e02ac06c801f016d036646d800f015620e406c88db107204c47f0967b020904c646d88a9015604c4b3d8f228263000c041808f0126025c048837f076e0d7c1b18dff04c609449da865b07c618dc3aa8735026240147b981bf187904c63aa969708b200e206cc6510126024404a89411fc224f41bf83b706c637fc5d38f5b1fe651ec0df80d88157236c043883914de0186829898a801f000c007806111b603b450d4061907202aa007c20b06d626940078a0f02ba20ec0ba4023827a3c6a007c003134a1cfc0078a150d461d8446d883902e9003e0078067141e29bc4b78061134a051c4a1800f0f16008cbf8890c80c329bc4b7800f00ce283c3c58023121a000c0418a1b2b52059c4a1400f800601844d38a0f017a29bc4d38a0f00060eac00740ab94de05d2030c093012a29bc4b793f3139d003e1f1824f02e9000e098800f0046000a007c00f00c2000c0bc85d312b9003e001800f012202540bc80ab05a2204489f85d32b8a0f8c55f842f1dce26d2055c00f02f202ac7ce8ab482f35f7c007414781220254aef4137a37a49c2059d2ad2a4d000e00180b3000604dc0bc89310d8a051a0bcc003012204c4486806111fa02541688811248e3f84483414780c2000c47e800f011e024404a806703be470c494891307c63ecc12b869b0c723c8440a41378006051a030c061000604dc55085cf127505d64b78fe1139d04de09b85cf00c217545214137800605d44928179112204da0bcc00f0f0e0184001891f0126025c2dc818f123904de41f813682eb018400185d30b96247a030c06102ea1754531417580c2000c49d414782f6249203fca6f1339018603085d300fd02ce537890280ff000c0bc8061800604c4030800300fe051c483407f8006024c04a8a8f00fe416c0498095151e210447b968707c65934007407f8d92003c09880b302ea061403f80db94de034a03fc83b11561b24007808f02fa242c0ef80db00fe25cc0ee8976830b5cc44c94175801e024c0ba8ab52cc64e2c18d89c082eb3e7400741478baa275206dc0031326036c4c58067019904f612893f2826f000c0988093012a241c547890c81671e143c38ab48157000c0bd4061921a008e2ea89f8801f05d4001c003001e5bdc54c400f836e000e0988605028e000c3a8800f0156025c048809500460fd403083c71ee6423c0dd8313207e0ebc20f824b2dc24282030c093012e0182011c093012e008c030c3c92009008e04b80950046537c1e3908e8047025c1e490ba80070414055800f0046104c049809701220254001896713960fdc1ef900b1efa20f40e1881705a252a457240038156003c01184130126025c0488095151e0fe441e884120163df440b88f7037e06ec7d69049000660243bf813d0e820b441f191c31381000e0498095151e210447b85d9000626d42e597a913624d044d6400381260254547883b10660fe40d2874506b202e400186151351008e04989cf143628344d2840324a2210447b85cb2376602c50285d926822802007c093004617640598137001e273c4d2925124da6022007ca6f026e02cc01185d901260254007896d03aa25aa007c0ab004617640598137027a104c0078ec70126))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7419c4005805a020c3b281630e7646e402a85a7014a001460e80b71d2d029606880b717d9015674280b7182900162af859509221f1c09980bf000a05c402a80dd283e182202ac55f0a7e137c329963480872f245378d3101a234cc5178c2c8037020c128801b102a232406f95b70de60b1402a82b5059e0b4c191832b028e010c82281651745010e0438251003623cc0418a9711961d8446d882506da0dcc3918355036a010c0524147810e0984adb82510036232404186fd0da256d44df8147208a28acac44147803623240418a9711961d8446d882524aa3474ade8d20814b020c0438a9711961d8447088ad04c20e1437c84fb014a1ef43dc87ff05021a0488295b51b7a28449128147275d015604182510036205446480df010e56dc1c2875925e21b4437f86fd06460cac0b29045152e232c3b088db104a0db41b9835500aa0b4c27d81b5008602943de87ff0502424c14e906a80ab0944041801b102a232406f92f10eb21b440b286ff064601520b2c6c708b50156043827304c21904adb8251003623cc0418385208a2a5c465876111b6238441288ad24aa0db439183550576202c40687ff108621cc3408165244a01549d741659d6a36f200dd19d11ba05941b640038006006a0bcc00307d105d6001919682b3000c967414780065d9a09ec0031119048e00181228277000c3d04131800657da097c0032925041600182e681eb000ca3f40ed800647d206cc0030f95031e001922e818b000c3e440c38006206205fc2970dd500fe01f8db6817308aca6680f524c902ce13b8b550ae902ae7ea83a6814717d4a66409783fe4b9a04acc8318124d5473740939666175469b40919706175470c408fa632576203fc31f2c4d017e63185d51611012eac9805f1cfe012c6f483811ce629bc643806f19f6593473c9199054a1cac09c8573234e117c41488a122162e7c73e8a4f181901be02f809280c305644a3405f80be012c6f480610cf639ca030c061181a02dc9aa804b1bd21a8c34c8e7d28d239e2030c04b1bd20184041968d1ce61a8c05e8a4f1cf90186048804b1bd22a8c14f8251004e018c096934c809701bc0308e7f07b2012c872406f80c239fc7ce8e7d0d3e01fa030ca6f190e012c03086a901061a843538e7d19f61b1473c8e732a465432030c061011e39f404a8c0d00de0eac73c4095811e39f45378c87093e4d54739878100ce560a037c00300c20e145378c8700961d9447088ad11b6209454e809517160d5c016968d1c8e39cc23f86d900de1a0c183846508c208e44014095811e39f4025876511b622a424f87811ce62b64710408f80c20f141c28a6f190e023c24f8aa3012a025c739806f08c6388204bc2930eaa5dfc3248b3e812b012c3b288e10f4e023c6d38095181a44d42978e20812b5a3402586f300c20f143ad849f1ad901865378c870eb633ec0309241134e39ca047c04b012a29bc643876511b6209404782511e3639cc12b8c0d2cf6564a047ca6f011e321a04ac6a90d4239f49b58e7881235a34739408fa4aa3552025c04b1cfe0f64be3918f1c8e1684735404b811e39cc55185a50096391a047ca6f190e0244030809119f60f648b58f9d1cf239f434b808e81230244049cee71cfd024655185a51c8e04bc530408f94de321c1c2806114de321c1ec916b1cf218e404794b708be15cc2bc855702724afa047ce79114e22bc416842680c3127c3288e7f0d4e02f4029935500c101be001849f153a33ec0478e7f0d4e4d54606802d1c8e60142d280c705ae39e446d88e111521e9c36482750cb24e5c12a825907560f1414987231cfa0674000923d0da20a1437e806f0ffa2004299879702761e7a047c49f154644f4b3183c90f0a0e647358e7d1c8e14cc2d093f080ff571473c4061a786303202fca6f190d008e3a292e0802304e4122400f800602fa003c4252b49000e01180110006003c46d800702c61cec1f186470e7a1c84076808f15023c6c1288267020a49fc4ce40238022000c00788db000e03b40418ad126aa01fa008c003001e236c00380ed12ce000c00788db000e058c39e80ed005a2a02003c02313de01fc04a8007139644cc41d919d000647e400788db0e7e1d84418974701720044061805f2a261a8ca94918a80bf025400389cb226620ec0ae8ad08047003c46d8003004646e402f8093012a001c001873925a21b4400788f12986236c42591c124e25b3418f86f70c3227044da86c5243d017e0498095000e000c39c92d1001e236c4188011018a030cba391f9038246e2011c00f11b6000c8dc80230d8e1b144f186a313cd008e00788f1000e2684a6286d10006017c05780bd0ba6278c011890680bf003c47880071342531436888db000646e402f802313c61a8c35389e700e6274a011c641137e1d6403d845b2956008a02fc00f11b6000c00389a1237223c4a62884b00a6278c03396550dee279a011c08f135d003e0078839000e024c04a8a6f12da2a3c4ce400f90723f84001836b104a003c4a080232a4e2684041829f2d1a0182011c8391fc22754007894100060dac43a808f012e02441288f1b004e01840bb83f10ae6117c2f984ff07c6174402e80af13ce14bc4e9846b00be15d2007c36b1072204c04880951f6604144d38060800f02cc00780ab0006024c04a800700ae03b44f793f300fd) (ReplayFast.packedGroup 6 0xca40054043808627d406580292aee5f7c6ba958f2a8e54020a3c02914de04a69d88c3e81971b24065410b98b259347da40cb8216032c5378c2d175a317c3628043019629bc61f83f90052064c1948421109244fcb43964d18b1042e5378fb50197032c36380d081971b240658bed008635fc0858cd70d8a064c4f692dc82171dc409740cb8086032c6b7810b025104ceb43859311ed001e1fc80072d0d04be89e80288197032c094c6c50325032e065810b8ee200a489e86c902162f8cb7b844282170ca412b8fbb2a86329a065c5d10d921bcc021877100522f546ba82572c9a44f46bc89ed031a1b4c0b44043a76200a608591a901a204a40d78a6f010600a405b8fb5053e09440218791004e059cbe14043ae0606bc1df80d10326020c537800511b63ed414f825104aa02dc41c8825070a00f40138fd7073a0694930829300023c4414292e726b21ff4203811d0fc6065c55898068053042c8d481af003e042c8d48129035e0014472885101a2064c0418a6f026600a462f8c3f0ade578c12995cd1a32108436885d9175a07f418f8ed1019659b2014c10b235206bc00288db104a00a469983b524c100a608591a901a204a40c981af000a236c014813310722094041814700862f5409791ed001a019432382b50da22bda0a3c193035e034401e8083053e094400288e10f4e236c41c88250d920fc403c81471a2235e4930945102720ad415e93591ade06442e682130bee35ca0a3c6c900f20fc40c9803d01060a7c128800511b623843d38839104a01946918d2d0b9a00b40bb82930eaa191ca288d27033a3f448a585f70d6e0d9c19982032ef901964cf81fd00c904ce08591a9025206bc0418a6f03260344099814716ca2c145a08b2f007a47b4006865516bd051e53785d5189e03440418a1c8267042c8d48129035e001447280d1032629bc02181330baa051c5d68bed0b262f520a3c029189d04ce5788029160904a68d4810b035e46a40948901234104be53780d1021625145d68bed17d2010c5ea873902f104a608591a900ba314c094800511b244fc46d882514de04bc1f8802d05de04247e78177027205542b9807d2afe174484289211ba104be53780d102162eb45f491b7008501961fc80648253001446d808314de034405b97b918a62d62080c42f014903b6411952681bb001446d88250132495205fc0572ab5029e537826e80f705ac066406d814e394c03d826d00f6029c7298a7523e611dc9f08b7b0d9e01b4a7289ae814f029c05f83a7010629bc63b829f04a2009c70785cd2dee390a05fcee7014f397467684db1c1e392c06e8d9507fe29bc63b80a711e223cc47b882510662144a9391a70baa27942108b270845029e06e8d9514de31dc03d80a511ca17545bd8ee3074e3b14a338e58814b5314880851507fe0d44428882d0f5210842119527232a03f40ed812e80f7067c03d8e5317fe095c06e8d95014a39641948e5d1f763522052c07b1ca602945378c7717fe095ca988ced0f0a03746ca86c509ce3972052c07b1ca62ffc1d380b714ea29bc63b93550d4e0544084407b80f603746ca8bff14de31dc05f966319da02944118825227e212c05340dda7620e9c03d8e5300ae136c00f8e4a80f70e9c537807b18ed02fe26d8e4a814f1e1c72e9101108a5152052c35106da54a41288f1b1ca501ee03d80a519d901ee4d3838523b2061c03d40a5800a236c41289a724aa352203dd50d262e11c4239406f8e821b4c34b8639114222b488184c90d0100f636986970c720e14002803d2936029c9298b6711c2132445687a70ffe11f4ade8505020203b2036c46f00d901560338bf08063001446d88250062015478d82511f5e18fcb7a96ca80ab001446d88251e360944018837302724e02018c67b14de015402280311e36094400288e10f4e020c03d80a5017e30fc0378c40817f1ce407140a5aa42313203dd77f14de0154022800511c21e9c0418baf175a01bebde944080ab00c4537863f0106019c36580d318e6551c03d958d18e2449a018c63f087e00c4b65400594de029402a80832372058c39e8c7b000a30040378e570e7639743238a83053e09442458a8b004e018c75a40a580aa020c8dc81630e7a31ec0028c0100de395c3b2839f27862872037c1630e76020c8dc873d00aa397454186ed05fd001602a8005010646e40b1873d1cc24d5472b801b1e35015604181630e7646e4016932700aa2b7460e8a6f193e4d540948e9680ab4c9c22f898f027200b404181630e421c7c8dc80a500aa306432c88af105a29bc016836f1771015602a80832372029405f806f14de599c9aa8ed6817f4cd42b3957a814b020c8dc95a700de020c8dc85cf0b9a46c45ba4055805a020c8dc80a501ba0152052c0bf005a020c3b291b90b4e037456f80a481bb02fc04191b92b4e564a05fc02d0abe020c3b281630e761cdc8dc8add183a3a2c05b85a71d2e380478d938522f22d4a002c08302c61cec39e91b9000a0eac72e4005817e0014033898f264e075c97740bf817e00142a18fa8817f001403381630e76020c8dc8e9702c61cec04191b914de575c9aa802d183900160418765000a058c39d873d0e6e46e41cf8e5d1f8e46aa002c0832372001405f849f251d02fe00281630e76020c8dc80bf010600148dc8ef12b4e1e045ca40bf9c02)) (q (ReplayFast.packedGroup 6 0x14c67a854106924dac00386a11cd9028602a806b276239c406c967b0141036605093b11816095c67c835100961d1454d822d26d6001c1d38d530d3618e41b883cf23f502869d8959880ab0154963406b94de4ec46418c8500a601ac63f40738cf6001a035ca6f00ce5652023c7430b061dfa00ec40306b220ec42088dd106623dc8e098090ab61764a648e408033000c029926280070e140298b4b00060e140298b9c802b29bc64c4003870a014c39f801d14de000c3b088d911ca44fc052954c80070e140298a6f003a000c3628015063e0064023806b04fa01cc36880d880e71b141ff838500a61c5438b878b01420f2c0398b971ca60df4aa040a19d0201ce323936680d70d4418f86f307fe1cfc08293bb106e1b4407e871501421e2c5524047870a014c00e8a6f0006005418f86f307fe2c3464986e314ee1e2c06d97ef24e601ac003401987fe0bf417c93bb06a2093200ac6f307fe0e14029873f294a002cb2a884d11ba20cc89c8015060e0e3c1c695d9069e160c6498f0918e9005628a83ff0e7e1b8445e87d90ffe229435585a5003207940b0801506ba0a0c8ca4019871a0e441ad828280070e140298a6f003a0ffc39f8047294a002cb2a884b109a212441288dd106644e400c86db2a9a02a40f283ff0e7e0d44aa191a72bb202a41c989090466012408d800280330e140298a6f0025000e00c8002808f00741ff807322723a9c9f594e911b21bdc17e81db0a2a03f441780470dc101ce1c2805314de0ffc39f807301da03bc37b8329244a2be45da88f7234e21440d9842281db01cc1c2805314de00741ff873f15863a4c0228c170c8e0d441908327014209f407a86d12ce239542d28909113a03b207aca6f008a036604c8a7280e729bc1c2805300260e14162805314de00741ff873f01de1bdc91288f111e623dc41c883310a25f642118b3727de30d2035c5d929920e1402986c524b201cc7248885047e009a023c8471126036407a806b071900761c2810b0ce20ffc39f875b14de011c00596550da2213446e883323721a8433a80072bb20a8400e404794de0e140298047000e1a84013825124825532023c31f14de0ffc061838500a61cfc1d88b99008a011c3b0822311b623640fe8825105e045a023c35107fe1cfc0928675008e06cc41b41258d42001c1ff80c30e7e4fd4a5188f111e623dc18f88251066214421181fd14de045e1d88045234e02a404691ac8217014caad410586a20ffc39f88370bae576430c87a92b45036e06d8e8281f72c5c00340ef9046209489f884b17ea1df2062c739106a473cb4587a50db6012416388ea81871a74bf3404d8d52001c34e8739009a36cc32380c304fa22e4af392e71b2620ec42088dd106623dc2ad8762818757649dd923f1061013634e804d117257649dd88330dee4732026d2e723f2210437b88f72449004ebaa80451ac629440098c170d92030a009cd05008a36d4baa87390026528c026808e80275d546da80451ac63414528801315861ce4190832701420134912948b11e20b1ca65404d84fa5d546da80451ac634140098e930c8e05043689671009a395441185a5113a42d2050d3bb106e175c28a86e103b6224c06240138e720284038831f064e0414085932f00265762061cd05158636d407d80a1018601c603884210cea03ba061c739063e041417b810b277620dc2eb851501fa076c061410b84fa19d498082512915041697396911076094441995db260103ee39c8e930c8e03ec08592e70c3a596441d8841107220cc47b884b2bb202a43be91d70ab6108c17c811b0a2a0412085c2b50d7a1b44a459761277503ee39c94a31f7647e4a528515046a203a077c84d10665762026c0451caa3414528890880873a0405b8c0e80531a7c35483a6804712d4003ca6f00524ec402680071af2008c077802900861e1c00380fb0e561cdc3a8857519a204e41ff91a71046209489f884b0efe0426422842281f7010c8cc802881df00a4003810a81a33eecc0b948a81970ffc418884b11e2465408b84212202531418380fd0bd60562021c043009b57140144043873a001e0038023ae065f7c01440078046001c53780ef1841008e07d80070086032c014804d1f3a064c369940d004623c447b8a6f107221445d681472d9a09b49c881ab07e22c12026c02901a23e7431c840300861d040c9818d0da650345438ead2fc2008c478806b04fe5eec0078447024a01340b1400780523e7400380fb08060d443a086710326503447888f3104a20cc930839102720424152802882130e14014898f02124ec4209938b0932180c7f840fb80862f2419e8fd71dc600a2003c00702aa064a003c0430052001c5de97c50086001c5e486f307f203ec0c6806e800f001c0b380cb228e04bc6538b1b0266461465a400780521e1c8a380290f121e1c3b98fd71fa61b4c3a0800680df18e436993f51876213cbf088f111e623d407e806f0c3e22a44588805296e11f444084f7294d010e09481550326010c01480fb2536095c1a78353194e1d441e38922825329bc0aa81930da6010c3a08029184230b409483c3187d04a6194972681df00a4b318fb4808703bc02180d114de00a40aa81932c4a04a20b1c4f702e905567ce802881df010c068802901de3e740c940ef8d2e03ba021c74100523e740c986d30086) (q (ReplayFast.packedGroup 6 0x17c02a86c500ea2f6c51780b707de311203ac00b00be0154039805d00361ce403a8955179a301c0bc9087176101d6005805f00aa01cc62980b680e701cc02f804d000901ce00580cf00a9013646d882500161bcc0238d9f14de353463f925506a601aa00dc05f000a236489f800b008e01541f8968d2362006c6cf8e411d3a398cbd48d4c8037002c02a83f11d3a006c02a91b100be001446d88a9009a017c005805500ba1ce40238e17015e3994542817915b2494c078808b000d013600288d9227e174469b97a91c11006e005805507e2011c74e95908017011c02f8a6f0036002c6d18e6f1522320c0268c09012a02dc12b80830c1e33dc02595332a8629cc50c961b06420c9c0f285830a2a04f2026ca6f0016320c0238da300be013400288db1aa220941a9836d00d6012a026c0470016368c67b86c900aa006c737805f009604b439f8a6f19062a4454a8d5102f239d402880750d4e4d34003400b808e017c02a800b009a012c8dc88db11b220e4417808126aa01cc0478cbb0122030c12995d9117246c497396988123011c9438cba811f0154023805f009a002c040935500e62f6c503804b1516345c8e7813900ea46d2039c05f009a002c0409355009646e446c913f11ca024412a810100e62f044aa8bcd001b46e4472885111b244fc46d8839302247b44cf94c324e200340f0830301fa14544044073809a017c025800b010246e447087a711b620e4412807300aa0fc436482f100ca04b4047803d1a6e353c32382930eaa46c403a8eb50916001c2fd8694811f002c02f804b2372236c41c8825010201541f8806511ca236489f810119550206005805f009646e4472885111b620e40398a6f008e0154622808107e21b240478c25272230c2047c04d009629bc0238c4500be00f46188c8101f20032040c04714de311402f91b911ca21445d8832924e230c2026c04b003629bc63f80471b3e002c02f8d4d07f203148f6400b80be006c537804701061a8c34e8d9f19ea31fc0258e6d0e7e0d441ff8647009a301419495cd011e002c426884904fa1b4446e8833227e59c43b1855b1c81013602f808300361a8c67a8a6f18fe011c6cf804b07fe0d44162804d1a9901ce00d8a6f008e017c12880810d46367c039804a81030944040809180be006c920829f19ea001446d882524aa3532040c251009629bc00d8c7f00be011c622873923724f9c47087a708be318c4bf805509ee44d42b98177176101ce02f873901061a8c67a8c7f07fe03bca93401b94de011c02f968d00e6368c6228bdb1e36094400d8cbb01224902039cf1b00be01cc0408cf7000a236c4128a6f1906094492a8d5081033c6c128805f00e6024c02587390156020407140ab80be5a345e080832d162f32049d68d14de30945d880050106236c47088130f4e269c06f40738096017c02a968d14de06941ff80731522320c604815d01fe213447983270846531488081db0a2a04c43f989a71432543430c870a80e70ffc02f873f2d1a29bc03980ff176257340058f1b10961b44128811080e7017cb468a6f06522ec40ae8f1b11e60944a6286f72481016632086c7036201649f680bb1745011e03980930156398c02a809300e60fac74e8e6f008e007c67a404780aa089403980931a9a29bc63f805f00961ce41f584030e0a20c446d88f11692576405487633012054c736827d02b6011c2ec86d11d923902055c07301265672028d1b911b620e4a12805124b5024e02f805507d6015c1df80930f1e0e5446a84390d85024e02f80b70126587c601409394de024c0668a6f0689024e049805f00ae001446d88a9010602ac128825d04d61a4c09c8ea90cc102ae05596f1015d02ae19d805500be015c00288db10720fac1a99297056a0f741fa8a7c8127017c02b808314de012c02a942112fe277405b968b12ae094417440738d8e402402a95b700e50206048805e80e755dc966405f9cd2017c54d805500e6086c9e140739cd2015403987fb000d01ce70f805f1ce2118c5378c851816095c6a98e6912be1a9434d8e7b28ee0e9a02fd68d012639ec70f805f0a5e01ca02fcc0b012639ec02a8e6916723694194804b1aa6233c19486c70e02017c98b94ab0101024e0338e6880bf1b4436980aa80ab01544d180b92cc6017c58f85d519b5017e05c878700be036c025809301670ffc4118825227e212c0849100812707248d3405594de015402980050106236c01382512f6e0d82035c8e510a2236c41c96cd24e25d2cb50405594de0d8405c860f153e01545c18f1b00ce09445c3809100d61d8446d88e1104a21b41b98139131e4e042bc8b770062001c22f85a5170a049c5b44055a6ea015401382650baa291405940558172019c02a802704a2036400288db11ca209442883730126175457a93dd1b05036605c8067257a024408f929e80d729bc58480d900d5036e02a8b468127175470e405580be4ec44d1804b00aa020c01382512d16024a02fca6f00bd02e63ee979681430f4c05c4055a76201544d140518da20142048c6a900e501560358055012201cc35480a1023e0a6a050ca6f2b29024603580a10122001a06cc11f163d0286a03943681233c7c02a86a900d629bc08f836080d7014c0484055a76201540358e7b00a639ba035c0550142014c035938f1cc501ae03580a100aa) (ReplayFast.packedGroup 6 0x22c02b803d236e2f4a021c00d00ae001447087a701061bf4368808b003e194405581a1008502ae0068abd00ad02a6006805714de022c00288e10f4e020c5dc803d176e02a407c86fc815329bc00f80c10a622eba052d811298606442ec85b300e50036006808b811602da051c19100e73bec005400d801a2f5c0068a6f17562f1c039800511b62094930804f8272013a04ad38b001501ce006865117762f5c2e680730015024e31d92bb0e4d01964cf8065298607f43b9970e801b022c05e800511b244fc46d8825010629bc9998091028600340664091815e1744047400d92b2003403d408f97965ee4617408b80b629bc029800511b622a4041802704a2022c02386608117014c041802704a2001446d88251152194432d93b50e460db4634875513920d82023c45f008d016e8d8821f2dee567c02d81d081030e14a5e93208073066c08c803880e75bdc001400d84aa0032034c06913862b9c55b8a7b02be27a202ac13900a901c60389570806700cc8e940719c62017e2e68059adee002a02ad75f24c2064441187ab0b89013e9c58048809b04dcc0840498b9a002a00dc04d1b2e01246c9801b1b0217542e685d1168a002c6c88561271615cc09c81571d8a470c22f8c4317b201b412b814a809b36040b9801b0ba236443c380491b2627f4b26806d0d2e44f465c87671b3658943959239001d012600d8f9d1b2e360402a88c71b3653746c887870702001c95a804e80374f8c6c08d9b009a053402485d100363642024cd99009a005c02488e10f4e001c3c080311b2e013e535806c809301346cc8005009101366cc8a0300b2364c02f804d11b6001402780bc809b366402f80591b2601345378c4314065ee410d8bd880bf366402c8d9300a6001446d8825115229bc621804d004e0944a8a40599b021754ad88b4480ab20945378c431e36094492a8d1480a319ec00b404d81061a8c34c80f71b2e51a4036403f8ac2252c9b285250111005e009803f009a56dc00b404d807e09cc009404b88de56dc51381452512066c02c4049802656dc024846f08ee26bcab780128093004cadb9167007d011e2e693a1001500fe78d8013802602f4029814d003746bc0e8821f2b3e50249e19665039616f431740138036004c0038cbf00065d5468d803f2362364a01fcdb70b4a0b5c9f588d9117e00fa009c01b14de001c02680030026326402385a52362395a023d3cb02724e2c7874013803629bc02680130096000c8d88189008e2364472913f105e0122025c3ff000603c41e591b118e9004e026801b000629bc0098c530e7e001c0258bb5182e1aa43b088d911ca44fc080404b8c1e0ffc0d2873f000e012c0228ac300a244e42d28c3880a30ffc46c88e5227e20bc42880a5298a4404054965508461b7436f81e5064e0562026c007003629bc0098d07178a1ce46148caf06a605042d385a519fa33ac4c791b1051a04e474e923d0d523412009c01b0026007600192628027006c537800723620fc400e804711b623644128839227e004c6148d0719d6013467e8ec51a0a1aa40328cae809b5d5492b401da3624f0c0c44013800e007435086a907e246c400d8a6f009a004c7608189008e3b8446c88e5186a44fc052404d800e1aa46b28e571c0e3a6c2d2890e803b46c467883f114de1d8446d88d911ca44fc428804d044607f4210831f00a2015400e8c9880ab46ec41a85d90bce1b44075800a80a331d43828d46809b006cbaa4049a796543402483510e7e0e4c42894e91d4e0ffc9f59417014a59548ca851505fa076c33c827f01fa031c091937080971aa4af04047a3825d4200dc047259643c402383d30036015c003802704a200944bc80bf009616940268051264e33aa028c0072a4e20b447291b9098212bc25d84c72192431477692df0a3246049949465014646aa026d0f1008e009c012805702de395a025c02704a2543402b9262808f59ec05f967b00ae555420d80072cf6015c02386a9038d011eb3d8057038e001cb3d8057008e337c711881d0d921b4c716805106f5011e8dc88e10f4e29ac2e88cfd1d021b2402880ae803b1c146b2401b80ae43c400d8c95003a5924064401da1e2006c02b8c290e7e001c64a801d291223843d386a919321e3c02383eb044a319c2978703063e083421d4047a1e2015caa6401d8b4e16940668c751b92028c3ae401ba1e2015c00d86c5228a553200dc0cd0dd22762005c00b02060152005c04b0016011c02f8055003601cc04082c50b6a367c67a83ff009a46e400e8e6d0d42001c5378c7f011601c4731831f0761007602f8073008e006c04082c500aa002c2da8cf51a9a0d646cf83ff0d8a496437193450c8e0ad418983dd003a5b9a045c0550016017c023801b01020b142da80731b3e559467a408180e6017c023801b001601540408ec50116367c67a8e6307fe0f2c8d88e4081175a34040c073001601542da8c0480eb09441d440738016017c023801b0d8a1ce402a80bd1d8a0fbc0398bdb12aa2f345d8817928ee301a039c07300aa002c02f804700361b1405e83ef00ea30941ac8c451d8a1bcca3b8c812a2601ac929407580e6006c02f8047001602f43c586c50e724d5412b953d0d4e034400394691b4101ce02f80470036002c02a80bd0d8a0fbc3c58cab1a2e30c40599528803701cc00d800b008e)))) (q (q (ReplayFast.packedGroup 6 0x457d40318002304a013c0011d1900960008d00803b000471f40198002350200bc00116a100560008b3c802300045d4400d80022c4a004c00116fd00160008b2880071a6c0034001802a009c0028a6f003200340338025000605bc00380010106005498985a50071000e0028001010629bc00c800d00ce00542a1952d26c62e9c13d808d05160f140044001802a004400680670006000400b89bb02a100160008005002a556a002c005002a4e2c5f8400580a2001446d882504a2005453781391855003600a80110002003400b867b0039003600288db104a006400a8a6f0002009c1288033001a27243aa803124aa43ba006c015001900ce00288db104a0054537803306c204341fe4033802a009c1398261283e2d32018c00511b244fc00a801114de010a00cc031002a0044013826d003100c60198015004e09ac128801114de001446d88d9104a44fc018803b271604e41b9804380860112019c033002a009c135825d26a600cc00a802704ba22140058a4f04da0004555403ba83e158400a8fcb199500ce00a802704da2404018c001002a009c1369172805b15840054015a36229bc01880152d1a3c6c130804b262d005601680311d3a00540168033278500c6a04802c802b00040088033002e001447087a70106001c02780310076005468d8bd126c2358a01dc017000a23843d38083000e00445378001008a2ed49b08c48802b00cc00b8053002900c60198017000a236489f88db10722094041801114de00046c38c6700ca34ea016c033002e001401d877507e200b478d95b70c82033c018900904c244244a380e501d215cc305853d1e2d00ee02480112e0a1d6c06a86c7255d00b646c913f11b620e40009555005a0dec052803a809f005c00288e10f4e020c003801100023a6c7198c1926c236da019c04f0066293c03183f10d92004c2b9857500f211ac0a2934d0e220182027c0330302012600096f726f900ee0088001142500ce33d87fb009219ec3fd8011005a000401d8a130cf600043fd83f926fa1ce4019402d8002029a00ac0110002361c68d804f000229bc0088c4924c21734411882d001623940028db7117e32fa008c015005a015402b83eb00ba001446d882514de004403e405d805a01540008a6f00ba001446d88250ba20dec6339261027202ca02ec0870059015e02a802d0002021caad4055803e00b600b940f005a45b43c78015000201544c785e9256e514c8b980b12021015600b9437005b005c33d802c80770004aaa40338ac200be02a938a805b005400083d3215a556a00ac015002e00bcb4680012cf60f4c046820f2ab5005600a825106760854b4686c902422a2c894802d17221ba410e8341029a02b49c48033007500b604c8015acf65a3400288db104a00b419d8a6f000201ec02b925518ea00541e583f514fa276202bd68d005a0cec0008d471aca0f2c1fa8a7d304500d601b80350705014e00288db104a236489f883901060192024c00106f5010e02182290baa2c5458196871601010e6348c6f185e5a1c620403980024dba006d1730003003400085610091004e2b085630e5e1b240e98176800300043288043004e0fc4029801300ba106c19d8b91043a15cc042814d14fa4b4c9bd81491f7a00e4b6e401380a60004021802707e2194400980bd04be1b2402b8061825a0afc2fb914b06660baa02ec00511c21e9c46d88a90106010c0138a6f001a000432886c900ba0184003945f0c6e01ac0c594410b9a1b44005957b0d7501ae006800107e23b042e880d280c3010c01380011516014c58b405d8086009c0008a8b00a603ec00288db11520034a2f87230e3e020c2e6923d02720252029c00d283e0122021c9190002097413580530086015e328934d0025010e128804280a7094402980438106010a01dc03923c1003600686a30076009c1288053000a236c454865b0c6e0a7c00086c900ae1ccc2b18561036204b41b0809d00c1015e00686a30076009c12880530087001446d88a92472198201fc82524bd00ee000800d0de61b2403c8177235d003601d800100d60fc48d880430d9a017420d800d13f6363c6c08d892372236c454937f1b0a10043688ed12b2200fca7c845c8087000403591b10076362c71e80572cf6010c1fa833b14f901ae0358d3f011e062a035c053000200ec78a86cd004e09440418d8f1a262d0cb458c4107da4dfc2e98d84807701ac01d8d4280d700ec035808b011f0374029408b9c7a01748db8e3880d700ec5378c6e8077107400686510eb6000401d91b911b2239489f88510116530c2ec806b011e29bc06697a918c1023e53796cd03fa3f34022406ba3720d4c035968a811700348dc88db000234fc0458ec11d8a0fb40138c2f04a25eda045c0af1a7e174c598805d1a7a594c05780010ba62cc44eb81770ae5010e70883cb1c4d003632880011232020c009821b00a500060068057000229bc045801f008654bc07940438002003402b800511b6007c3628a6f0f1a20940419151004e2e240484001811600340008057003e2dba01ec5c300150006054800d00ae29bc045800511b2236c041801f007a010c0558739000202bc298808e80030efc41c882511520e1492a92610126096409c80b3181e0a4c0008f1126b24b9c08e813a8167172c04a40ab982a14c45fe403d801a) (q (ReplayFast.packedGroup 6 0x104a01fc00b189500f60058db88077002c66040398eda000201bc76b000100d60058dac8063002c6df402d801636f2013c3d90001002600095c500fe023499b858b01ae039c004400d8016003c0668dad1b52005c65e8dab001a18f43a286d306a218e42be88b2804b3b9c000401d800200740f6961d011a45ac8d28ee70e56162c976894b01ae039c01e8f130012015c0dc96fc803b437400e90d1002a438200ec013003345ac0004017aab2017c715401380fe59749e3400ba7620002002c00f21a50006002968d00010016537806b000a013c002806b0baa017c00b4005800a000478d8013005a000400c846f0016552401b8a228033004c04a8013005a0064005c09b001500660a290450001004e00e85cd00aa173400c85cd000a000403f801300d20144033804c8027000403f806100f6179c06a93b706520112000c07100ba0004012803f002629bc2e6808500aa006403280528027001401f8001004e1b2403c80130ae62c5c235864f1da20afc0374027807e3b140344025800a007402c400180b6024c002800100fa01c402d807f004a018c02480af14de173403980cc804b009453785d10032172c04740258ba229bc012803900e2003402d806b00fe012c1d580748003009401c8071001a016c02e8251004e01240258a6f0ba6021401d96290001009e0388025001a016c00285d1004e173453780350062033203ec05b0126017402d83f90155009602d806914de016c055802d00b602242b9845f00e2024c045808f0ba201f4012408f80ba0fe4038807f00a2014c04280728117016c04b808b013a017403895ad014d022602d806b000a02d401ac02d00b601fc2b98fbd25a60ecc4d98035210a1b94044407380e6482202dc0050122016a026c04b06520132039c08f032223cc03940918122001202ec00500ba024403580a880bb01ac027805d00b60012048c14d043e3edc9e193b303e24b92032d255104a212c411913f00fe0fe49a39271202a064418f807300a201942e883b100c501ce3a1877f0bb2179c039404da76e01342ec85e7014501ae0358069007d023e016865e810f21bc415403184ae00c2012c0cd004a00c203fd7c72362001203ec03100e20334057825712be10c401c400b813e002a037c6c10a46038202bc05721b501ae9d88dc9000900762e6801c80af437c2db9006808f0ffc01540039b72000c6da4043acbe52b42a9404188e2152a01fc02d235e001201cc099000601c201ac02d0079001e265800680671284003402f8956001a014c4a9000d007e2608006802b12bc003401188fe001a007c5a1000d003635280068017172400540099dce04aa002c08f0ac215d400780050eaa023ca0f813e800b00142ea8a6f00a6004401480510e86023c2b08057002a100c017400594de0034002808f0ac2004401480090e8600bc00a400580660014008807d002a0fe400f801680670034019802900fa0e1401a80a1002d00d61a88029001201ac0478561002201f4307803f07fe212c06584228067023c2b0800f00fa021c0198a6f001a019c03882570f16197c40a925900fe29da014c029001e01f40478567120100a603e93270abe478c237912d011d003e03e808f0ac2003c95b85f5006a5f743c5804323c6165a007c08f0ac20044007809900fa011c03380390da6478c00380290082024402a806f08fa22b445888f511924eac37f94f107ea0c7c186804e80df023c02385610c6e1b1c216941f2aee2d32020c07d008e019c01c808f0ac2478c00380290132004436987410baa0024020852f14d61554be488c7119217642f585ed10ea21ac458936500de1a142708637060a029422f84cb242a13fa052d36509d61b1ca0f938d0cda492c822406f8132001c020802908f9011e007809900e2005403785d5006629bc0068257008e24d45cf406f94de003c02a801500860264038808f283e01f402982571d3a0fcc116814f000d010e01c8071011e1584008809900fa15d42b9845f15fa09a42ec852b2b9e3bea01cc0390baa012a007c2c5013201f4047941f0ac202c400a80110166127c09a857300e2117cb3d80430baa01ac01c8017014a003a021c0990096010c71a804f001f0fe4007806e802300442ea801c8167001c00a80b100fa02cc53790f9016d005600c85d5002902de04c80b70baa012c0298133009d02de04c8741007600e400b80290da614bc21540b39202023a058c07d011e019c5278900804b06a401240ad834e001a055c1070031025e01885d100a9021e0438ec0810b014c12b8054810714b400340698b62020a000c41b236201d4034841b236201d41f880a70126173400580010ba20092000c085034a0d4400085d1015e24140fe8705019501d6042801d00a60124027801900a2015c2ef961b05be01d404b40a9809e01762e8805c80d317440314001800201a2038c00100e1029e000828e814b00040b6409d80022c72020c0010081026600083a6812700045324091800229fa047c0011345022e0008aee810f00044e840858002343a041c0011cd101f6000956a80f700044cc406b800224ca032c0011cbd018e0008e4e80c3000463c405d800236ba02bc00119c901560008bfa80a7000463640518002384a027c0011b19012e0008e3a8093000471440438002296201dc00116e500e60008ba48067) (ReplayFast.packedGroup 4 0x2400e802100aa04542a5854f0096399a001c009003a01540278b190016000c00c807f00263f7c0038d0919de008c67f40078012007402a8b192dd2007c00c800707fe005c7308023801e0044869401f8042015485f90390056430430c8e4c800f01b40238e9e80070024010800100320154537803d007600fc001801f0096014401b801b0e56004431885730aea0a2422f813900ee469c0438006803f01540188019007a002400e8b19006a01fc009801b2dd2004486a400980fe009429580090032008cb2e802f003e00a486b400d801a006a017c01900465974869802f21c9008e012852b0042006401190cb208600cc869849b277a149c92290e30c5e439c30d80168047009429580210032008c01490c509364ef4922862f005243142938525219a42dc30b80168043009402c804f00320154010804100124cdc02981128083152c056402180721cac0bf857480030094022804d0ee200e43948667009e006402a867b0026010400e80570002020c0104057a17200a485f404380b6152a010c02100ae339a005c00b0085000e00580028043002c04040018042000202dcb3b000101660f6800080af002ca5e405591de0002029c00b045d01468448000809f463c000404d8ede0002025c787000101260058daa8037002c00d40458016))) (q (ReplayFast.packedGroup 2 0x3c10340018012007402a804f1632001c00d80192416000c0008a6f00220014369800b021e154c28e800d222d00160278009003a001c00d80192416001400b400b80423c4a003c055000e47a4004801d248a153a003c00700aa002400e80510a95001e004801d0032482c0108007035a428c00a90a6800f) (q (ReplayFast.packedGroup 1 0x401c872b004a013c02c8009003a008402a8573246e135478940018012007402a804300fe001c004801d0032015400d804f16325ba40008049005a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36182 : (runProg 6 (evenMask 217) (s36182,get4 s36182 0) p36182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7350,(R u1 Z3 1)⟩,⟨Z774,Z4435,Z774,Z774⟩,⟨Z1562,(R Z5284 u127 127),Z1562,Z1562⟩,⟨Z2440,(R Z5701 u127 127),Z2440,Z2440⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3696,(R Z7596 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R Z4619 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,Z5392,Z1787,Z1787⟩,⟨Z2635,Z5838,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),Z4058,(R Z7799 u108 108),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R Z4938 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6854 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4285,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1339 u122 122),Z5029,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2194,(R Z5599 u102 102),Z2194,Z2194⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7005 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3550,(R (R Z7393 u108 108) u116 116),(R u65 Z21 65)⟩,⟨Z798,Z4477,Z798,Z798⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5315,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R (R Z5731 u102 102) u127 127),Z2472,Z2472⟩⟩,⟨⟨Z247,Z3757,(R Z7691 u28 28),Z247⟩,⟨(R u84 Z1001 84),(R Z4647 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z5415,Z1819,Z1819⟩,⟨Z2674,(R Z5868 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z398 1),Z4092,(R Z7845 u108 108),(R u1 Z398 1)⟩,⟨Z1184,Z4959,Z1184,Z1184⟩,⟨(R u71 Z2018 71),(R (R Z5520 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z6881 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4315 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1379,Z5049,Z1379,Z1379⟩,⟨Z2247,Z5627,Z2247,Z2247⟩,⟨Z3325,(R Z7034 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R Z7448 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4520 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z5341 u102 102),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5790,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3824,(R Z7738 u28 28),(R u7 Z308 7)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1835,Z5440,Z1835,Z1835⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6762 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4199 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1222,Z4979,Z1222,Z1222⟩,⟨Z2064,(R (R Z5540 u93 93) u102 102),Z2064,Z2064⟩,⟨(R u57 Z3029 57),(R Z6930 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z684,Z4359,Z684,Z684⟩,⟨(R u76 Z1426 76),Z5214,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,(R Z5652 u127 127),Z2339,Z2339⟩,⟨Z3382,(R Z7200 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7491 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R (R Z4550 u102 102) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1715,(R Z5364 u102 102),Z1715,Z1715⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5815 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R (R Z7761 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1114,Z4724,Z1114,Z1114⟩,⟨Z1871,(R Z5459 u102 102),Z1871,Z1871⟩,⟨(R Z2848 u53 53),(R Z6825 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z515 u12 12),Z4243,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1270 121),Z4999,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5572 u93 93),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6976,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4398 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5249,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2409,Z5680,Z2409,Z2409⟩,⟨Z3441,(R Z7276 u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R (R Z7358 u28 28) u108 108),(R u1 Z7 1)⟩,⟨Z782,Z4441,Z782,Z782⟩,⟨Z1571,Z5289,Z1571,Z1571⟩,⟨(R Z2451 u127 127),(R Z5717 u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3725,(R Z7616 u116 116),(R u76 Z185 76)⟩,⟨(R u84 Z944 84),Z4623,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1793,Z5397,Z1793,Z1793⟩,⟨Z2656,Z5845,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),(R Z4068 u93 93),(R (R Z7813 u108 108) u116 116),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),Z4944,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5500,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2912,(R Z6861 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4290,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1358,Z5034,Z1358,Z1358⟩,⟨Z2207,(R Z5603 u102 102),Z2207,Z2207⟩,⟨(R u126 Z3303 126),(R Z7018 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,(R Z7421 u116 116),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),Z4485,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1633,Z5321,Z1633,Z1633⟩,⟨Z2490,(R Z5736 u102 102),Z2490,Z2490⟩⟩,⟨⟨Z271,Z3776,(R Z7714 u108 108),Z271⟩,⟨(R u84 Z1017 84),Z4651,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1823,(R (R Z5420 u93 93) u102 102),Z1823,Z1823⟩,⟨Z2683,(R Z6729 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z4099,(R (R Z7851 u108 108) u116 116),(R u65 Z418 65)⟩,⟨Z1197,Z4964,Z1197,Z1197⟩,⟨(R u71 Z2023 71),(R Z5525 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R Z4326 u102 102),Z654,Z654⟩,⟨Z1386,(R Z5056 u127 127),Z1386,Z1386⟩,⟨(R (R Z2264 u12 12) u42 42),Z5632,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3339,Z7050,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7455,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z4528 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5346,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z5796,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3828,(R Z7743 u28 28),(R u7 Z315 7)⟩,⟨Z1079,Z4686,Z1079,Z1079⟩,⟨Z1839,Z5445,Z1839,Z1839⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6775 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4207,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1227 84),Z4984,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2076,(R Z5554 u93 93),Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z6945,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4366 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u76 Z1430 76),(R Z5223 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5657 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3388,Z7224,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4591,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1736 u42 42),(R Z5368 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5821,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R (R Z7766 u28 28) u116 116),(R u71 Z332 71)⟩,⟨Z1123,(R Z4730 u127 127),Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z5474,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2857,(R Z6837 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z523 76),Z4254,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1282 u93 93),(R Z5004 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2123 121),(R (R Z5580 u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6981,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4413 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),Z5253,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,(R Z5686 u127 127),Z2415,Z2415⟩,⟨Z3449,Z7302,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,(R Z7379 u108 108),(R u1 Z13 1)⟩,⟨Z787,Z4449,Z787,Z787⟩,⟨Z1585,Z5295,Z1585,Z1585⟩,⟨(R u46 Z2455 46),(R Z5722 u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R Z7649 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4637,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,(R Z5402 u127 127),Z1799,Z1799⟩,⟨(R Z2663 u116 116),(R Z5852 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4074,(R Z7825 u116 116),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z4949,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z5509 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2924,Z6866,Z2924,Z2924⟩⟩,⟨⟨Z599,Z4302,Z599,Z599⟩,⟨(R Z1364 u28 28),Z5039,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2233,Z5618,Z2233,Z2233⟩,⟨(R Z3315 u127 127),(R Z7023 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z7434 u28 28),(R u65 Z30 65)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨Z1646,(R Z5332 u93 93),Z1646,Z1646⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5741 u102 102),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R Z295 u102 102),Z3784,(R (R Z7728 u108 108) u116 116),(R Z295 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4655,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1827,(R Z5428 u93 93),Z1827,Z1827⟩,⟨(R u117 Z2755 117),Z6743,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4111,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R (R Z4968 u93 93) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,(R Z5530 u93 93),Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z6920,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,Z4339,Z663,Z663⟩,⟨Z1390,Z5200,Z1390,Z1390⟩,⟨Z2295,(R Z5637 u127 127),Z2295,Z2295⟩,⟨Z3353,Z7155,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7459 u116 116),(R u65 Z63 65)⟩,⟨Z864,(R Z4535 u102 102),Z864,Z864⟩,⟨(R u65 Z1695 65),Z5354,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z5801 u127 127),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4691 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1848,Z5449,Z1848,Z1848⟩,⟨Z2825,(R Z6789 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4218,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u57 Z1239 57),Z4989,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u102 102),(R Z5563 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3048 121),Z6965,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z704 u110 110),(R Z4374 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u84 Z1435 84),(R Z5229 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3415,(R (R Z7253 u28 28) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z4599,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1752 106),Z5382,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2613,Z5826,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3882,Z7779,(R u7 Z336 7)⟩,⟨Z1127,Z4925,Z1127,Z1127⟩,⟨Z1928,(R Z5480 u127 127),Z1928,Z1928⟩,⟨(R Z2876 u127 127),(R Z6843 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z538,Z4266,Z538,Z538⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5009 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u106 Z2171 106),Z5589,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3201 126),(R Z6993 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4421,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1546 126),(R Z5260 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,Z5691,Z2425,Z2425⟩,⟨Z3471,(R Z7328 u108 108),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,Z7389,(R u1 Z17 1)⟩,⟨Z794,(R Z4466 u127 127),Z794,Z794⟩,⟨(R Z1604 u127 127),(R Z5302 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2461,(R Z5726 u102 102),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,Z7657,(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4643,Z969,Z969⟩,⟨Z1815,(R Z5407 u127 127),Z1815,Z1815⟩,⟨Z2668,Z5860,Z2668,Z2668⟩⟩,⟨⟨Z387,(R Z4080 u102 102),(R Z7830 u116 116),Z387⟩,⟨(R u71 Z1172 71),Z4953,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z5514 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2928,(R Z6876 u116 116),Z2928,Z2928⟩⟩,⟨⟨Z629,Z4308,Z629,Z629⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z5623,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7444 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R Z4510 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1655,(R Z5337 u93 93),Z1655,Z1655⟩,⟨(R u57 Z2509 57),(R (R Z5746 u102 102) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3795,(R Z7734 u28 28),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),Z4666,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1831,Z5434,Z1831,Z1831⟩,⟨(R u117 Z2764 117),Z6755,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,⟨Z1217,(R Z4974 u93 93),Z1217,Z1217⟩,⟨Z2055,(R (R Z5535 u93 93) u102 102),Z2055,Z2055⟩,⟨(R u57 Z3019 57),Z6926,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z679,Z4347,Z679,Z679⟩,⟨(R u84 Z1422 84),(R Z5207 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2321 u61 61),Z5644,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,Z7176,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7482,(R u65 Z67 65)⟩,⟨Z884,(R Z4545 u102 102),Z884,Z884⟩,⟨(R u65 Z1703 65),Z5358,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5808,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R Z7753 u28 28),(R u71 Z324 71)⟩,⟨Z1105,(R Z4706 u127 127),Z1105,Z1105⟩,⟨(R Z1867 u116 116),(R Z5455 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2833,(R Z6808 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u106 Z486 106),Z4225,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1248 57),Z4994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5567 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6970,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4386 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5238,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2401,Z5675,Z2401,Z2401⟩,⟨Z3425,(R Z7261 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3690,(R Z7592 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z910,Z4611,Z910,Z910⟩,⟨(R Z1761 u102 102),Z5388,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2626,(R Z5831 u127 127),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z340 7),Z3939,Z7788,(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z4931,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5486,Z1937,Z1937⟩,⟨Z2888,(R Z6847 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z575 76),(R Z4272 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1331,Z5023,Z1331,Z1331⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5593,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3231,(R (R Z6999 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),(R Z4427 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,(R Z5265 u102 102),Z1557,Z1557⟩,⟨Z2431,Z5696,Z2431,Z2431⟩,⟨Z3491,(R Z7339 u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7353 u28 28),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z4436,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨(R Z2448 u127 127),Z5705,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3697,(R Z7601 u108 108),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z940 u20 20),(R Z4620 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,Z5394,Z1788,Z1788⟩,⟨Z2637,Z5840,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z361 71),Z4059,(R Z7801 u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z4939,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z5493 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6856,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4286,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1340 u122 122),Z5030,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2196,(R Z5600 u102 102),Z2196,Z2196⟩,⟨(R Z3237 u61 61),Z7006,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3563,Z7396,(R u65 Z22 65)⟩,⟨Z799,Z4478,Z799,Z799⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5316 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),(R Z5732 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z268,Z3762,(R (R Z7693 u28 28) u108 108),Z268⟩,⟨(R u84 Z1002 84),(R Z4648 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1820,(R Z5416 u127 127),Z1820,Z1820⟩,⟨Z2677,Z6724,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z402 1),Z4093,(R Z7846 u116 116),(R u1 Z402 1)⟩,⟨Z1186,Z4960,Z1186,Z1186⟩,⟨(R u71 Z2019 71),(R (R Z5521 u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z6883 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4318,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1381,(R Z5050 u127 127),Z1381,Z1381⟩,⟨Z2248,Z5629,Z2248,Z2248⟩,⟨Z3326,Z7035,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3610,(R (R Z7449 u28 28) u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4523 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5343,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5791,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3825,(R (R Z7739 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R Z1070 u93 93),Z4681,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1836,Z5441,Z1836,Z1836⟩,⟨(R (R u117 Z2771 117) u125 125),Z6770,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4203,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1223,(R Z4980 u102 102),Z1223,Z1223⟩,⟨Z2073,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2073,Z2073⟩,⟨(R u57 Z3030 57),Z6931,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z686,Z4361,Z686,Z686⟩,⟨Z1427,Z5215,Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5654 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3384,Z7208,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R (R Z7529 u28 28) u116 116),Z87⟩,⟨Z895,(R (R Z4551 u102 102) u127 127),Z895,Z895⟩,⟨Z1724,(R Z5365 u102 102),Z1724,Z1724⟩,⟨Z2596,Z5817,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R (R Z7763 u28 28) u108 108),(R u71 Z329 71)⟩,⟨Z1116,(R Z4726 u127 127),Z1116,Z1116⟩,⟨Z1873,(R Z5461 u102 102),Z1873,Z1873⟩,⟨(R u117 Z2852 117),(R Z6827 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z518 u12 12),Z4247,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1271 121),Z5000,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5574 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6978 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4399 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5250,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2411,Z5681,Z2411,Z2411⟩,⟨Z3443,(R Z7287 u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z7364,(R u1 Z9 1)⟩,⟨(R Z783 u12 12),Z4442,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1574,Z5290,Z1574,Z1574⟩,⟨(R Z2452 u127 127),(R Z5718 u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3727,(R Z7627 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z945 84),Z4624,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,Z5398,Z1794,Z1794⟩,⟨(R Z2660 u116 116),(R Z5846 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4070,(R Z7819 u108 108),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z4945,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z5502 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2913,Z6863,Z2913,Z2913⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4291,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1361,(R Z5035 u127 127),Z1361,Z1361⟩,⟨Z2212,(R Z5605 u102 102),Z2212,Z2212⟩,⟨(R u126 Z3304 126),Z7019,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,Z7425,(R u65 Z27 65)⟩,⟨(R u76 Z803 76),Z4486,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1634,(R Z5327 u93 93),Z1634,Z1634⟩,⟨Z2500,(R (R Z5737 u102 102) u127 127),Z2500,Z2500⟩⟩,⟨⟨Z287,Z3778,(R Z7716 u116 116),Z287⟩,⟨(R (R u84 Z1018 84) u116 116),Z4652,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1824,(R Z5423 u93 93),Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z6731,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u65 Z421 65),Z4102,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z4965 u127 127),Z1198,Z1198⟩,⟨Z2030,(R Z5526 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z6913 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4334,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1387,Z5195,Z1387,Z1387⟩,⟨(R (R Z2266 u12 12) u42 42),Z5633,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7456,(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R Z4530 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5349,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z5797,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3829,(R (R Z7744 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1082,Z4687,Z1082,Z1082⟩,⟨Z1841,Z5446,Z1841,Z1841⟩,⟨(R u126 Z2809 126),(R Z6777 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4210 u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1228,Z4985,Z1228,Z1228⟩,⟨(R Z2077 u102 102),(R Z5559 u93 93),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3034 57),Z6959,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4367 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5658 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3654,(R Z7576 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4594,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1740 106),(R Z5370 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5822 u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R (R Z7768 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1124,(R Z4732 u127 127),Z1124,Z1124⟩,⟨(R u117 Z1914 117),Z5475,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2858,(R Z6839 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z525 76),Z4255,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,(R Z5005 u102 102),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6987,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4416 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1542 126),Z5255,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2418,Z5687,Z2418,Z2418⟩,⟨Z3454,(R Z7303 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,Z7383,(R u1 Z14 1)⟩,⟨Z788,Z4451,Z788,Z788⟩,⟨(R (R Z1601 u93 93) u127 127),Z5296,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u46 Z2456 46),(R Z5723 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3742,(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4639,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1805,Z5403,Z1805,Z1805⟩,⟨(R Z2664 u116 116),Z5854,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4075,(R Z7827 u108 108),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z4950,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z5510 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u116 116),(R Z6867 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z609,Z4303,Z609,Z609⟩,⟨(R Z1365 u28 28),Z5040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2234,Z5619,Z2234,Z2234⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7439,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4502,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1652,(R Z5333 u93 93),Z1652,Z1652⟩,⟨(R Z2504 u110 110),(R (R Z5742 u102 102) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R Z296 u102 102),Z3786,(R Z7729 u108 108),(R Z296 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4662,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1828,(R Z5429 u93 93),Z1828,Z1828⟩,⟨(R u117 Z2757 117),(R Z6744 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4113,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z4971 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2047,(R (R Z5531 u93 93) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2963 121),Z6921,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4342,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1391,Z5201,Z1391,Z1391⟩,⟨(R u46 Z2299 46),Z5638,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3355,(R Z7156 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7470 u108 108),(R u65 Z64 65)⟩,⟨Z869,(R Z4536 u102 102),Z869,Z869⟩,⟨(R u65 Z1698 65),Z5355,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2564,Z5802,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z320 71),Z3835,(R (R Z7750 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4698,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1851,Z5451,Z1851,Z1851⟩,⟨Z2830,(R Z6791 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4219,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R u57 Z1242 57),(R Z4990 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R Z5564 u93 93),Z2081,Z2081⟩,⟨(R u121 Z3058 121),(R Z6967 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z705,(R Z4375 u93 93),Z705,Z705⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5234 u93 93) u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5672,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3417,(R Z7254 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4602,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1753 106),Z5383,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2619,(R Z5827 u127 127),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z337 7),Z3883,(R Z7780 u116 116),(R u7 Z337 7)⟩,⟨Z1128,(R Z4926 u102 102),Z1128,Z1128⟩,⟨Z1931,Z5481,Z1931,Z1931⟩,⟨Z2878,(R (R Z6844 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z545,Z4267,Z545,Z545⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5010 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5590,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3203 126),(R Z6995 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4422,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1547 u93 93),(R Z5261 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2426,(R Z5692 u127 127),Z2426,Z2426⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7390 u116 116),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R Z4467 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5305,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2463,(R Z5727 u102 102),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,(R Z7658 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4644,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1816,Z5409,Z1816,Z1816⟩,⟨Z2669,(R Z5861 u127 127),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z4086,Z7831,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z4954,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),(R Z5515 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2929 u116 116),(R Z6878 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z632,(R Z4310 u127 127),Z632,Z632⟩,⟨Z1373,Z5045,Z1373,Z1373⟩,⟨(R Z2239 u108 108),(R Z5624 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3321,Z7030,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z4512 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1656,(R Z5338 u93 93),Z1656,Z1656⟩,⟨(R u57 Z2515 57),(R Z5750 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3800,(R Z7735 u28 28),(R u7 Z304 7)⟩,⟨(R Z1049 u53 53),Z4667,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1832,Z5435,Z1832,Z1832⟩,⟨(R (R u117 Z2766 117) u125 125),Z6757,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z446,(R Z4119 u127 127),Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z4976 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2056,(R (R Z5536 u93 93) u102 102),Z2056,Z2056⟩,⟨(R u57 Z3020 57),Z6927,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z680,Z4348,Z680,Z680⟩,⟨(R u76 Z1423 76),Z5209,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2332,Z5645,Z2332,Z2332⟩,⟨Z3373,(R Z7184 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R (R Z7484 u108 108) u116 116),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z4546 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z5360,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5809,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨Z1107,(R Z4707 u127 127),Z1107,Z1107⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5456 u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2834,Z6811,Z2834,Z2834⟩⟩,⟨⟨Z493,Z4226,Z493,Z493⟩,⟨(R u57 Z1250 57),Z4995,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),(R Z5569 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),(R Z4387 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,Z5239,Z1461,Z1461⟩,⟨Z2402,Z5677,Z2402,Z2402⟩,⟨Z3427,Z7262,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R (R Z7593 u28 28) u108 108),(R Z163 u12 12)⟩,⟨Z915,Z4613,Z915,Z915⟩,⟨Z1765,(R Z5389 u127 127),Z1765,Z1765⟩,⟨Z2629,Z5835,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z341 7),Z3947,(R Z7789 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),Z4935,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1939 46),(R Z5487 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2897,Z6849,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z577 76),Z4278,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1336 u122 122),Z5024,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,Z5595,Z2189,Z2189⟩,⟨(R (R Z3232 u61 61) u64 64),Z7002,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4428 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,(R Z5266 u102 102),Z1558,Z1558⟩,⟨Z2432,(R Z5697 u127 127),Z2432,Z2432⟩,⟨Z3498,Z7340,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R Z7356 u28 28),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4439,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1568,Z5286,Z1568,Z1568⟩,⟨Z2449,(R Z5706 u127 127),Z2449,Z2449⟩⟩,⟨⟨(R u84 Z183 84),Z3716,Z7602,(R u84 Z183 84)⟩,⟨(R Z941 u20 20),Z4621,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,Z5395,Z1790,Z1790⟩,⟨Z2638,(R Z5842 u127 127),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z362 71),Z4062,(R Z7808 u108 108),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z4940,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5496,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2907,Z6858,Z2907,Z2907⟩⟩,⟨⟨(R u76 Z593 76),Z4287,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨Z2198,(R Z5601 u102 102),Z2198,Z2198⟩,⟨(R u126 Z3301 126),(R Z7007 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨Z800,Z4479,Z800,Z800⟩,⟨(R (R Z1631 u28 28) u64 64),Z5319,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2488,(R Z5733 u102 102),Z2488,Z2488⟩⟩,⟨⟨Z269,Z3763,(R Z7694 u28 28),Z269⟩,⟨(R u84 Z1007 84),Z4649,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1821,(R Z5418 u93 93),Z1821,Z1821⟩,⟨Z2678,Z6726,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z405 1),Z4095,Z7847,(R u1 Z405 1)⟩,⟨Z1191,Z4961,Z1191,Z1191⟩,⟨(R u71 Z2021 71),(R Z5523 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z6905,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,Z4319,Z652,Z652⟩,⟨Z1384,Z5054,Z1384,Z1384⟩,⟨Z2250,Z5630,Z2250,Z2250⟩,⟨Z3333,(R Z7036 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3611,(R Z7450 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4524 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z5344,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5793,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3826,(R Z7741 u28 28),(R u7 Z310 7)⟩,⟨Z1076,Z4682,Z1076,Z1076⟩,⟨Z1837,(R Z5442 u127 127),Z1837,Z1837⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6772,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4205,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1225 84),Z4982,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2074,(R Z5552 u93 93),Z2074,Z2074⟩,⟨(R u57 Z3031 57),(R Z6936 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z689,Z4362,Z689,Z689⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5216,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5655 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7548 u108 108),Z88⟩,⟨Z897,(R (R Z4552 u102 102) u127 127),Z897,Z897⟩,⟨Z1728,(R Z5366 u102 102),Z1728,Z1728⟩,⟨Z2605,Z5818,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z330 71)⟩,⟨Z1118,(R Z4727 u127 127),Z1118,Z1118⟩,⟨Z1893,(R Z5462 u102 102),Z1893,Z1893⟩,⟨(R u117 Z2854 117),Z6832,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z519,Z4248,Z519,Z519⟩,⟨(R u121 Z1276 121),(R Z5001 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5576 u93 93) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6979,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4403 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1473 u61 61),Z5251,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2412,Z5684,Z2412,Z2412⟩,⟨Z3445,(R (R Z7288 u108 108) u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,Z7365,(R u1 Z11 1)⟩,⟨(R Z784 u12 12),Z4443,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1579,(R Z5291 u127 127),Z1579,Z1579⟩,⟨(R Z2453 u127 127),(R Z5719 u102 102),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3729,(R (R Z7628 u108 108) u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z947 84),Z4627,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1796,Z5400,Z1796,Z1796⟩,⟨(R Z2661 u116 116),Z5850,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4071,(R Z7821 u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),(R Z5507 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,Z6864,Z2914,Z2914⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4294,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1362 u28 28),Z5036,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2226,(R Z5606 u102 102),Z2226,Z2226⟩,⟨(R u126 Z3305 126),(R Z7020 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7430 u108 108),(R u65 Z28 65)⟩,⟨Z804,Z4488,Z804,Z804⟩,⟨Z1640,(R Z5328 u93 93),Z1640,Z1640⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5738 u102 102),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z290,Z3780,(R Z7723 u108 108),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),Z4653,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1825,(R Z5424 u93 93),Z1825,Z1825⟩,⟨(R u117 Z2746 117),Z6733,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4103,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z4966 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,(R Z5527 u93 93),Z2041,Z2041⟩,⟨(R u121 Z2957 121),Z6916,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4335,Z657,Z657⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨(R Z2267 u12 12),Z5635,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3351,Z7139,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R Z7457 u108 108),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4531 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5351 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5799,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3830,(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨Z1088,Z4688,Z1088,Z1088⟩,⟨Z1842,Z5447,Z1842,Z1842⟩,⟨(R u126 Z2813 126),(R Z6783 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4211 u102 102),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1232,Z4986,Z1232,Z1232⟩,⟨(R Z2078 u102 102),(R Z5560 u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4370 u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u76 Z1432 76),(R Z5227 u93 93),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5660 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3412,(R Z7248 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3656,(R Z7578 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z4595,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1741,(R Z5371 u102 102),Z1741,Z1741⟩,⟨(R Z2611 u122 122),Z5823,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,Z3880,Z7771,Z334⟩,⟨Z1125,Z4921,Z1125,Z1125⟩,⟨(R Z1919 u102 102),Z5476,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2863 117),(R Z6840 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4259 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5006 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6988 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4418 u93 93) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),(R Z5257 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2420,Z5688,Z2420,Z2420⟩,⟨Z3469,Z7320,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z7384 u108 108),(R u1 Z15 1)⟩,⟨(R u76 Z790 76),Z4459,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5297 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u46 Z2458 46),(R (R Z5724 u102 102) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3746,Z7653,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z4640,Z958,Z958⟩,⟨Z1813,Z5405,Z1813,Z1813⟩,⟨Z2665,Z5855,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),(R Z4078 u102 102),(R (R Z7828 u108 108) u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z4951 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z5512 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u116 116),(R Z6872 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z620,Z4306,Z620,Z620⟩,⟨(R Z1366 u28 28),(R Z5041 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2236 u108 108),Z5620,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,(R Z7025 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R Z7442 u116 116),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4504,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1653,(R Z5334 u93 93),Z1653,Z1653⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5744 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R Z297 u102 102),Z3787,(R Z7730 u116 116),(R Z297 u102 102)⟩,⟨Z1023,Z4663,Z1023,Z1023⟩,⟨Z1829,Z5431,Z1829,Z1829⟩,⟨(R u117 Z2758 117),Z6745,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4114,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),(R Z4972 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2052,(R (R Z5533 u93 93) u102 102),Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6922 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u46 Z670 46),Z4343,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1392,Z5202,Z1392,Z1392⟩,⟨(R u46 Z2302 46),Z5640,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3357,(R Z7167 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7472 u116 116),(R u65 Z65 65)⟩,⟨Z873,(R Z4542 u102 102),Z873,Z873⟩,⟨(R u65 Z1700 65),Z5356,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z5804,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z321 71),Z3837,(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨Z1103,Z4702,Z1103,Z1103⟩,⟨Z1857,Z5452,Z1857,Z1857⟩,⟨Z2831,Z6799,Z2831,Z2831⟩⟩,⟨⟨(R u106 Z484 106),Z4221,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1244 57),(R Z4991 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u102 102),(R (R Z5565 u93 93) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3059 121),Z6968,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4379 u93 93) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1438 84),Z5235,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5673,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3422,(R (R Z7255 u28 28) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3672,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z4604,Z907,Z907⟩,⟨Z1754,Z5384,Z1754,Z1754⟩,⟨Z2620,Z5829,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z338 7),Z3884,(R Z7785 u116 116),(R u7 Z338 7)⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨(R u46 Z1933 46),Z5482,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2884,(R Z6845 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z573 76),(R Z4270 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1326,(R (R Z5011 u102 102) u127 127),Z1326,Z1326⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5591,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3208 126),(R Z6996 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4424,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,(R Z5262 u102 102),Z1553,Z1553⟩,⟨Z2428,Z5693,Z2428,Z2428⟩,⟨Z3475,Z7334,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7391,(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R Z4470 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1606,(R Z5306 u127 127),Z1606,Z1606⟩,⟨(R u46 Z2467 46),(R Z5729 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,(R Z7669 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z4645 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2671,Z5866,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z392 1),Z4087,(R Z7832 u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z4955 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z5516 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u116 116),(R (R Z6879 u108 108) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4311 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1374,(R Z5046 u127 127),Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z5625,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3322,(R (R Z7032 u108 108) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R Z4518 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1657,(R (R Z5339 u93 93) u127 127),Z1657,Z1657⟩,⟨(R u57 Z2516 57),(R (R Z5751 u102 102) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3821,(R Z7736 u28 28),(R u7 Z305 7)⟩,⟨(R u117 Z1053 117),(R Z4670 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1833,Z5436,Z1833,Z1833⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6760 u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4191,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u84 Z1220 84),(R Z4977 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,(R (R Z5537 u93 93) u102 102),Z2061,Z2061⟩,⟨(R u57 Z3021 57),(R Z6928 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z681,Z4350,Z681,Z681⟩,⟨Z1424,Z5210,Z1424,Z1424⟩,⟨Z2334,(R Z5646 u127 127),Z2334,Z2334⟩,⟨Z3375,Z7195,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7485 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z4547 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,Z5361,Z1706,Z1706⟩,⟨(R Z2584 u58 58),(R Z5810 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R (R Z7759 u28 28) u108 108),(R u71 Z326 71)⟩,⟨Z1108,(R Z4708 u127 127),Z1108,Z1108⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5457 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2842,(R Z6814 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z512,Z4227,Z512,Z512⟩,⟨(R u57 Z1251 57),Z4996,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2105 u42 42),(R Z5570 u93 93),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3079,Z6973,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z716 7),(R Z4392 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5240,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,Z5678,Z2404,Z2404⟩,⟨Z3428,(R Z7263 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3692,(R Z7594 u28 28),(R Z164 u20 20)⟩,⟨Z917,Z4614,Z917,Z917⟩,⟨Z1770,Z5390,Z1770,Z1770⟩,⟨Z2632,(R Z5836 u127 127),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4055,(R Z7791 u108 108),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z4936 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1942 46),Z5488,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6852 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4282,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1337 u122 122),Z5026,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2190,Z5596,Z2190,Z2190⟩,⟨(R (R Z3233 u61 61) u64 64),Z7003,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4433,Z758,Z758⟩,⟨Z1559,(R (R Z5267 u102 102) u127 127),Z1559,Z1559⟩,⟨Z2434,Z5699,Z2434,Z2434⟩,⟨Z3500,(R Z7343 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z7357 u28 28),(R u1 Z6 1)⟩,⟨(R Z781 u12 12),Z4440,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1569,Z5287,Z1569,Z1569⟩,⟨(R Z2450 u127 127),(R Z5707 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3719,(R Z7614 u108 108),(R u84 (R u76 Z184 76) 84)⟩,⟨Z943,Z4622,Z943,Z943⟩,⟨Z1791,(R Z5396 u127 127),Z1791,Z1791⟩,⟨Z2651,Z5844,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z363 71),(R Z4067 u93 93),(R Z7810 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z4941 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z5498 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,(R Z6859 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4288,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1355,Z5033,Z1355,Z1355⟩,⟨Z2204,(R Z5602 u102 102),Z2204,Z2204⟩,⟨(R u126 Z3302 126),Z7016,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7419 u108 108),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),Z4482,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5320,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z5735 u102 102),Z2489,Z2489⟩⟩,⟨⟨Z270,Z3775,(R (R Z7695 u28 28) u116 116),Z270⟩,⟨(R u84 Z1008 84),Z4650,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R Z5419 u93 93),Z1822,Z1822⟩,⟨Z2680,(R Z6727 u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z415 65),Z4096,(R (R Z7849 u108 108) u116 116),(R u65 Z415 65)⟩,⟨Z1196,Z4963,Z1196,Z1196⟩,⟨(R u71 Z2022 71),(R Z5524 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6908,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z653,Z4322,Z653,Z653⟩,⟨Z1385,(R Z5055 u127 127),Z1385,Z1385⟩,⟨Z2259,(R Z5631 u127 127),Z2259,Z2259⟩,⟨Z3335,Z7046,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7451 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4527 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1668 1),Z5345,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5795 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R Z7742 u28 28),(R u7 Z314 7)⟩,⟨Z1077,Z4683,Z1077,Z1077⟩,⟨Z1838,(R Z5443 u102 102),Z1838,Z1838⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6774,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4206,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1226 84),Z4983,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2075,(R Z5553 u93 93),Z2075,Z2075⟩,⟨(R u57 Z3032 57),(R Z6942 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z692,Z4363,Z692,Z692⟩,⟨(R u84 Z1429 84),(R Z5222 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5656 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R (R Z7562 u108 108) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z4590,Z899,Z899⟩,⟨(R Z1734 u42 42),(R Z5367 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5820,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R (R Z7765 u28 28) u108 108),(R u71 Z331 71)⟩,⟨Z1121,(R Z4729 u127 127),Z1121,Z1121⟩,⟨(R Z1894 u53 53),(R (R Z5463 u102 102) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2855 117),(R Z6835 u108 108),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4251 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1277 121),(R Z5003 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),(R Z5579 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6980 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4411 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),Z5252,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2413,Z5685,Z2413,Z2413⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7366 u108 108),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z4447,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1584,Z5293,Z1584,Z1584⟩,⟨Z2454,(R Z5720 u102 102),Z2454,Z2454⟩⟩,⟨⟨Z194,Z3732,(R Z7646 u28 28),Z194⟩,⟨(R u84 Z948 84),Z4631,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,Z5401,Z1797,Z1797⟩,⟨(R Z2662 u116 116),(R Z5851 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4072,(R Z7823 u108 108),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z4947,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z5508 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R Z6865 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4295,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1363 u28 28),Z5037,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2232,(R (R Z5607 u102 102) u127 127),Z2232,Z2232⟩,⟨(R u126 Z3306 126),Z7021,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7433,(R u65 Z29 65)⟩,⟨Z808,Z4490,Z808,Z808⟩,⟨Z1643,(R (R Z5329 u93 93) u102 102),Z1643,Z1643⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5740 u102 102),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z294,Z3783,Z7724,Z294⟩,⟨(R (R u84 Z1020 84) u116 116),Z4654,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1826,(R Z5425 u93 93),Z1826,Z1826⟩,⟨(R u117 Z2748 117),Z6741,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4110,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z4967 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,(R Z5529 u93 93),Z2042,Z2042⟩,⟨(R u121 Z2961 121),Z6919,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u46 Z659 46),Z4338,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1389,(R Z5197 u102 102),Z1389,Z1389⟩,⟨(R (R Z2268 u12 12) u42 42),Z5636,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3352,(R Z7154 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7458,(R u65 Z62 65)⟩,⟨Z859,(R Z4534 u102 102),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5352 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5800,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3832,(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4690 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1845,Z5448,Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z6786,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4212 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,Z4988,Z1235,Z1235⟩,⟨(R Z2079 u102 102),(R Z5561 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3047 121),Z6964,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4371 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5228 u93 93),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5661 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,Z7587,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4598,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u106 Z1746 106),(R (R Z5372 u102 102) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5825,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R Z7778 u108 108),(R u7 Z335 7)⟩,⟨Z1126,(R Z4923 u93 93),Z1126,Z1126⟩,⟨Z1925,Z5478,Z1925,Z1925⟩,⟨(R u117 Z2864 117),(R Z6841 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z535,Z4263,Z535,Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5007 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5587 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6989,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4419 u93 93) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1545 126),(R Z5259 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2423,Z5690,Z2423,Z2423⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R Z7388 u108 108),(R u1 Z16 1)⟩,⟨(R u76 Z791 76),Z4462,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5300,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2459,(R Z5725 u102 102),Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3750,(R Z7656 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z4642,Z961,Z961⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨Z2667,(R Z5856 u127 127),Z2667,Z2667⟩⟩,⟨⟨Z386,(R Z4079 u102 102),(R Z7829 u108 108),Z386⟩,⟨(R u71 Z1171 71),(R Z4952 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z5513 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u116 116),(R Z6874 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z621,Z4307,Z621,Z621⟩,⟨Z1368,Z5042,Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z5622,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7443,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4506,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R Z5335 u93 93),Z1654,Z1654⟩,⟨Z2507,(R Z5745 u102 102),Z2507,Z2507⟩⟩,⟨⟨(R Z298 u102 102),Z3789,(R Z7733 u28 28),(R Z298 u102 102)⟩,⟨Z1044,Z4665,Z1044,Z1044⟩,⟨Z1830,(R Z5432 u102 102),Z1830,Z1830⟩,⟨(R u117 Z2761 117),(R Z6746 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R Z4973 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2053,(R (R Z5534 u93 93) u102 102),Z2053,Z2053⟩,⟨Z3018,Z6923,Z3018,Z3018⟩⟩,⟨⟨(R Z673 u30 30),Z4346,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨Z2310,(R Z5642 u127 127),Z2310,Z2310⟩,⟨Z3359,(R (R Z7168 u108 108) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7481 u116 116),(R u65 Z66 65)⟩,⟨Z882,(R Z4543 u102 102),Z882,Z882⟩,⟨(R u65 Z1701 65),Z5357,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,(R Z5806 u127 127),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨Z1104,Z4704,Z1104,Z1104⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5453 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2832,(R Z6802 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u106 Z485 106),Z4224,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1245 57),Z4993,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,(R Z5566 u93 93),Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R Z6969 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4380 u93 93) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u76 Z1439 76),(R Z5236 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5674,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3424,Z7258,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3689,(R Z7591 u28 28),Z141⟩,⟨Z909,Z4610,Z909,Z909⟩,⟨(R u106 Z1758 106),Z5385,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2623,Z5830,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z3886,(R Z7787 u108 108),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),Z4930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1935 46),Z5485,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2885,(R (R Z6846 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z574 76),(R Z4271 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1328,Z5021,Z1328,Z1328⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5592,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z6997 u28 28) u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4426 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1554,(R Z5263 u102 102),Z1554,Z1554⟩,⟨Z2429,Z5695,Z2429,Z2429⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3548,(R Z7392 u108 108),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R Z4471 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨(R u46 Z2469 46),(R Z5730 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,(R Z7690 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R Z4646 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,(R Z5411 u127 127),Z1818,Z1818⟩,⟨Z2672,(R Z5867 u127 127),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z396 1),Z4091,(R (R Z7844 u108 108) u116 116),(R u1 Z396 1)⟩,⟨Z1182,Z4958,Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5519 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6880 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z647,(R Z4314 u93 93),Z647,Z647⟩,⟨Z1375,Z5048,Z1375,Z1375⟩,⟨Z2241,Z5626,Z2241,Z2241⟩,⟨Z3323,(R Z7033 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7447 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4519 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1658,Z5340,Z1658,Z1658⟩,⟨(R u121 Z2535 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R (R Z7737 u28 28) u108 108),(R u7 Z306 7)⟩,⟨(R u117 Z1056 117),(R Z4671 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1834,Z5437,Z1834,Z1834⟩,⟨(R (R u117 Z2769 117) u125 125),Z6761,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4195,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1221 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2062,(R (R Z5539 u93 93) u102 102),Z2062,Z2062⟩,⟨(R u57 Z3022 57),Z6929,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z683,Z4351,Z683,Z683⟩,⟨(R u84 Z1425 84),(R Z5211 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,(R Z5651 u127 127),Z2336,Z2336⟩,⟨Z3380,(R Z7198 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7488 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z4548 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R Z5362 u127 127),Z1712,Z1712⟩,⟨(R (R Z2585 u54 54) u58 58),Z5814,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R Z7760 u28 28),(R u71 Z327 71)⟩,⟨Z1113,Z4722,Z1113,Z1113⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5458 u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2843,(R Z6816 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R Z514 u12 12),Z4234,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1265 121),Z4997,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5571 u93 93) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6975,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4396 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5247 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,(R Z5679 u127 127),Z2407,Z2407⟩,⟨Z3430,(R Z7274 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3694,(R (R Z7595 u28 28) u116 116),(R (R Z165 u12 12) u20 20)⟩,⟨Z932,(R Z4618 u127 127),Z932,Z932⟩,⟨Z1773,Z5391,Z1773,Z1773⟩,⟨Z2634,(R Z5837 u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z4057,(R (R Z7792 u108 108) u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z4937,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1947 u54 54),Z5491,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6853,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4284,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1338 u122 122),Z5027,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2191,(R Z5597 u127 127),Z2191,Z2191⟩,⟨(R (R Z3234 u61 61) u64 64),Z7004,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z772,Z4434,Z772,Z772⟩,⟨Z1560,Z5280,Z1560,Z1560⟩,⟨Z2438,Z5700,Z2438,Z2438⟩,⟨Z3501,Z7348,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36182 ok36182)
