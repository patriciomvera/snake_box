import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s35912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 900803493190123544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 105559559241786) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498697) (lf 7453178237092054122508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 85767007469579) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 8412535038512355262492) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 1116998268757999680) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 6272613643467817746454) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 900819990360948790) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 864785691555921964) (lf 7449468971) (lf 7449468971)) (node (lf 62127843385361) (lf 981902372954128470) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260685) (lf 7674638256163890004000) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 128649974611979) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957927) (lf 1035926877187440692) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909938767) (lf 828750301493461000) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 104465953521726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 8486403077401597247512) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695649) (lf 128649974612026) (lf 141300197695649) (lf 141300197695649)) (node (lf 129758144512202) (lf 7453250294686092181516) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 774698310208405636) (lf 864785695783780396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101166882275464) (lf 8633941003393546321948) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829174317131) (lf 8486466154184659615816) (lf 58829174317131) (lf 58829174317131)) (node (lf 2039929) (lf 747680008897871894) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029701) (lf 105562444922938) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 1035922479140929580) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 9150639022727563657306) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 7453250307880231714852) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 1117012563684425818) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 900819985864540214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 7674638242969750470664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 8191291226307494019142) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 810731504870522904) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 981868288093667352) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 1035953265466703930) (lf 15235375299) (lf 15235375299)) (node (lf 13503521126143666995246) (lf 936831191234035732) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302673) (lf 819754091852234763) (lf 1302673) (lf 1302673)) (node (lf 1053937981793255562) (lf 963856088607408156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996941) (lf 8855473093253559795784) (lf 5167996941) (lf 5167996941)) (node (lf 140753998954686) (lf 8191246163922941165590) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 100615582834835) (lf 136348770959418) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 1053936877919010860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 9150666050922397696102) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 1035953267681312868) (lf 6375612447) (lf 6375612447)) (node (lf 16711688377) (lf 8486403093894271664182) (lf 16711688377) (lf 16711688377)) (node (lf 8634112179769926238370) (lf 909801898499457032) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342673))) (node (node (node (lf 40133852209157) (lf 1026904287253135384) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 774704902915325980) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1035933474257207360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140753663525040) (lf 792723697592205332) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5435957261) (lf 98965375418420) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 8043591158634331406380) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1117012562409111628) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1261025489527685140) (lf 1035937874518523976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973740197) (lf 7379562419573154644020) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 936823494652624904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 936849888971980842) (lf 3440941) (lf 3440941))) (node (node (lf 14966579351) (lf 8633778871607937433624) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 8855401025763917086774) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 909804095509004300) (lf 61029808365607) (lf 61029808365607)) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 106113677893785) (lf 7379562404179991855128) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421873) (lf 981894675969933370) (lf 106115691421873) (lf 106115691421873)) (node (lf 66528037642341) (lf 7305631306099873546252) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1663115) (lf 981870490002604060) (lf 1663115) (lf 1663115)) (node (lf 11208532105) (lf 85767007715356) (lf 11208532105) (lf 11208532105)) (node (lf 1477237857751474184) (lf 8634112159970596012096) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 7986798647) (lf 7674566193072293806102) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 100064618610742) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8633941012189639344172) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 1080981565830070358) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211535) (lf 936849888300892192) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 136347495530503) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 963869282746941492) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245099727) (lf 6272631650169745866760) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 108864000032838) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 981868287690899480) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 1026938369496236090) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129207784521898) (lf 7305703363693911605260) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 94563100622859) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 7896107269240841109532) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8634058121173113978952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 25233924200) (lf 7674611229068567592982) (lf 25233924200) (lf 25233924200))) (node (node (lf 10182836929063844724740) (lf 9060483130) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030849709) (lf 8043744281021662281772) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 1117018059967332448) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 7010555471708161441828) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638235) (lf 125353654517856) (lf 103914654638235) (lf 103914654638235)) (node (lf 136901614297269) (lf 1116992771199549494) (lf 136901614297269) (lf 136901614297269)) (node (lf 6778806339) (lf 936849886690279432) (lf 6778806339) (lf 6778806339)) (node (lf 3424585) (lf 936859780147445834) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155205) (lf 83572212318232) (lf 1155205) (lf 1155205)) (node (lf 12148056227) (lf 1026904284635856920) (lf 12148056227) (lf 12148056227)) (node (lf 1646725) (lf 900825483691229248) (lf 1646725) (lf 1646725)) (node (lf 13503516619794991923246) (lf 792718200033984532) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 98965375107124) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 9150666034429723279432) (lf 5436465227) (lf 5436465227)) (node (lf 2105585) (lf 936831192845123606) (lf 2105585) (lf 2105585))) (node (node (lf 118209782145171) (lf 963875882433953856) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 8855464070661142249516) (lf 3959873587) (lf 3959873587)) (node (lf 1761481) (lf 5903588682303826657288) (lf 1761481) (lf 1761481)) (node (lf 3162407) (lf 101166210727974) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 1117019160485757030) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629418) (lf 963870381587398710) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339044) (lf 999873891047030792) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 1116976279532273688) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239724199971) (lf 8412490002516081475612) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023060679) (lf 8043744292016778559552) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153054011597390000) (lf 104465953177620) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 819749695282135084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 999913480378728646) (lf 131948912312396) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3514795) (lf 7305676349792728727578) (lf 3514795) (lf 3514795))) (node (node (lf 10805780631) (lf 119855827861580) (lf 10805780631) (lf 10805780631)) (node (lf 101167217918116) (lf 8412580087702768582708) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698496154) (lf 6272568599774962565128) (lf 14698496154) (lf 14698496154)) (node (lf 3211569) (lf 7674737340853250474026) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293663) (lf 774702703892070424) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 8855419040162426601526) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214782563847118798886) (lf 76973196083212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 864774697781821464) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 141300197744825) (lf 1053952271081603130) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282196226605860044872) (lf 7010501415318493364236) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1053928081825677340) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 1026930672914759752) (lf 14027399367) (lf 14027399367)) (node (lf 16712130775) (lf 6493992586751244533782) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 1026920777309929483) (lf 5570224147) (lf 5570224147)) (node (lf 12819226795) (lf 900814489917128748) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773448) (lf 1035947767908532314) (lf 131955422773448) (lf 131955422773448)) (node (lf 3326223) (lf 891800694129475616) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 117656804655190) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015642742935) (lf 8855419039062914973748) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 7305658325498614562824) (lf 14967070879) (lf 14967070879)) (node (lf 3440961) (lf 999913478834339920) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 109960223064075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1053925882802569240) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1035947767908483130) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 936849886958714892) (lf 16175177957) (lf 16175177957))) (node (node (lf 385035) (lf 94567060471852) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 981870486714155036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 1053952271081799752) (lf 129207314768067) (lf 129207314768067)) (node (lf 2105533) (lf 855785094336987158) (lf 2105533) (lf 2105533))) (node (node (lf 47830836387863) (lf 125353654517818) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460909) (lf 981879283209945132) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 1080992560946430048) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277083) (lf 101166076461092) (lf 3277083) (lf 3277083))) (node (node (lf 103364831715482) (lf 128649974775819) (lf 103364831715482) (lf 103364831715482)) (node (lf 12416639129) (lf 8043645207327418089526) (lf 12416639129) (lf 12416639129)) (node (lf 15772459235) (lf 7305766411889671651336) (lf 15772459235) (lf 15772459235)) (lf 3195211))) (node (node (node (lf 188423) (lf 83571944030232) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 1116976278525444120) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 8412616123096857378880) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856716849) (lf 738678302235164692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 98961147199499) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 1053928081825988636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1053959967663112268) (lf 5302214727) (lf 5302214727)) (node (lf 17248952513) (lf 6493974574551758274586) (lf 17248952513) (lf 17248952513))) (node (node (lf 7896026202252887867526) (lf 1053947875249963072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 7896026217641687826484) (lf 12282388643) (lf 12282388643)) (node (lf 2040009) (lf 7305541231908302716936) (lf 2040009) (lf 2040009)) (node (lf 3309863) (lf 936839989340799014) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 6346382606463792283672) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 1035927976699068470) (lf 12953559221) (lf 12953559221)) (node (lf 15369789605) (lf 720652908340871180) (lf 15369789605) (lf 15369789605)) (lf 3277151))) (node (node (node (lf 10268844169) (lf 819740903416971292) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 810733699934355484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7896134315035445444742) (lf 981890278326222912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811059) (lf 936857579513495572) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1080962875944468532) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 900814488306401324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434569) (lf 1080989262411497548) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 936849887898239002) (lf 3211529) (lf 3211529))) (node (node (lf 12416458905) (lf 9328918604) (lf 12416458905) (lf 12416458905)) (node (lf 30239992635415) (lf 8412616116499787612212) (lf 30239992635415) (lf 30239992635415)) (node (lf 745501) (lf 7674521149379438624776) (lf 745501) (lf 745501)) (node (lf 3391797) (lf 891813893100847152) (lf 3391797) (lf 3391797))) (node (node (lf 53328528777233) (lf 8633850929201975492632) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575607) (lf 1053942375477149750) (lf 12953575607) (lf 12953575607)) (node (lf 135255434215622) (lf 6493929530858903093260) (lf 135255434215622) (lf 135255434215622)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 864779649611399312) (lf 900803493458673688) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115557171361) (lf 119852807847994) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098538) (lf 828753600296828940) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 819749699509993516) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 7896071240443822080028) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399305) (lf 1117002666804346952) (lf 14027399305) (lf 14027399305)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607))) (node (node (lf 97866870866067) (lf 1080963975187660854) (lf 97866870866067) (lf 97866870866067)) (node (lf 62126769446959) (lf 963864884029259820) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360086160) (lf 8486529214475047567450) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 119853210615819) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 1080962874132398132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338129) (lf 6494019600652427411464) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 12348932200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 702645113813434392) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 8412679151501408124952) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663171) (lf 126450683084858) (lf 1663171) (lf 1663171)) (node (lf 62129856929895) (lf 747680004065902612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 1080958477897957420) (lf 647215) (lf 647215)) (node (lf 783720904639398026) (lf 1053928081825824796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1053962173196812426) (lf 8634103157169387765832) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 17248805055) (lf 101165136936982) (lf 17248805055) (lf 17248805055))) (node (node (lf 84022336846697872777953286) (lf 128652189450298) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 8855419034664868462636) (lf 12953460881) (lf 12953460881)) (node (lf 14967038103) (lf 9150621013826612281444) (lf 14967038103) (lf 14967038103)) (node (lf 3178785) (lf 7453250308979743342630) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 136347495694343) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 7896107283534492270646) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007363) (lf 8191246156226359771144) (lf 15504007363) (lf 15504007363)) (lf 3391821))) (node (node (node (lf 1237127) (lf 83571944194072) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 9150666008041444212760) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 963875879145537600) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657386792259289136) (lf 891800691847462932) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1187857) (lf 981883684142137396) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 8855491083462813499420) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 1026940568519524428) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 720660609754202138) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 963880280480464968) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856932) (lf 900818886352912436) (lf 169328347856932) (lf 169328347856932)) (node (lf 136353804779672) (lf 720650709317615624) (lf 136353804779672) (lf 136353804779672)) (node (lf 3244331) (lf 7674638261661448142890) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 702645109854011416) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 8043744286519220420662) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616135) (lf 792710503452540940) (lf 61029942616135) (lf 61029942616135)) (lf 3490145))) (node (node (node (lf 1138699) (lf 864776894657298439) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 819740899189112860) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 1026926274868412480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023603) (lf 6272586621870053474326) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 100064886734902) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1026915279751823404) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 1117019159478976588) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326217) (lf 828753601639006240) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 125353654517836) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437512784544503578646) (lf 963869282075770932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1567305452923486236) (lf 7674539163777948139528) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3359031) (lf 891809490222497840) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293657) (lf 8412526029114077249560) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 8634103147273783115830) (lf 12819292319) (lf 12819292319)) (node (lf 135255433986214) (lf 6272586616372495335436) (lf 135255433986214) (lf 135255433986214)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 83567984459800) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926223028256) (lf 1026926274868150330) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642343) (lf 7674539165976971395084) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155211) (lf 85771235721244) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 8633895967397272535068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 8486529200181396406336) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 6493974572352735019030) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674638256168252833928) (lf 100064618446902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192721) (lf 1026938369496318038) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293453) (lf 792721502327144480) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 131948912148487) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957911) (lf 1053941275965358132) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 7305631303900850290696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 104465953570878) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 8633977029991542095896) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 131948912148538) (lf 141300197630113) (lf 141300197630113)) (node (lf 129758144512170) (lf 765688909446594572) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 774704907479523466) (lf 900814492534374444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101166882259080) (lf 8855301932278463594524) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829040083011) (lf 981894676372734024) (lf 58829040083011) (lf 58829040083011)) (node (lf 206716307161192) (lf 6494019608349008805910) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29139004465157) (lf 109960223064122) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 1053936877918847020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 1035953265466703968) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 7674611236765148987428) (lf 3293463) (lf 3293463))) (node (node (lf 2214830101) (lf 125351037239303) (lf 2214830101) (lf 2214830101)) (node (lf 106115288719541) (lf 100060658876470) (lf 106115288719541) (lf 106115288719541)) (node (lf 1859683) (lf 792708308187611144) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 936857581124190278) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 810731505138958360) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 8486484142194890063896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646787) (lf 1053967664244621370) (lf 1646787) (lf 1646787)) (node (lf 110620845065368920025317422) (lf 82470351585300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 819754097556504628) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 981870487116922908) (lf 1417261) (lf 1417261)) (node (lf 5436448781) (lf 9150620998433449492552) (lf 5436448781) (lf 5436448781)) (node (lf 17181687998) (lf 891795196571336726) (lf 17181687998) (lf 17181687998))) (node (node (lf 118207768879251) (lf 900825487650652224) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 1080958476085887020) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 9150666053121420951658) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227941) (lf 936849888703545382) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1080989263955099748) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 8633977046484216512566) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 8191291192222633558024) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 9739988966106397196292) (lf 1035911486239457304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 7895981168451274506268) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497987) (lf 1053947873035124800) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506990543024) (lf 101166210138132) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214731785) (lf 1026919680147488820) (lf 2214731785) (lf 2214731785)) (node (lf 103915460010125) (lf 810742497369554988) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 125351037239372) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 6494019610548032061466) (lf 3350935) (lf 3350935))) (node (node (lf 1261025489527685128) (lf 1080973870792310856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996995749) (lf 864790089602433076) (lf 103915996995749) (lf 103915996995749)) (node (lf 14899962058) (lf 74773770174472) (lf 14899962058) (lf 14899962058)) (node (lf 3457325) (lf 101166479114282) (lf 3457325) (lf 3457325))) (node (node (lf 14966841503) (lf 8855139800492854706200) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 981884780768084022) (lf 35738356244527) (lf 35738356244527)) (node (lf 56631493189671) (lf 936825693675880460) (lf 56631493189671) (lf 56631493189671)) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3482023) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 864774696439644184) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 109957605818426) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129454227529) (lf 7674566187574735667212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 85768349646859) (lf 1155085) (lf 1155085)) (node (lf 12416589991) (lf 981870486714007580) (lf 12416589991) (lf 12416589991)) (node (lf 14027399367) (lf 963880277192048712) (lf 14027399367) (lf 14027399367)) (node (lf 7986667575) (lf 720658410730946582) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 100062001020939) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 900814488574951468) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 1117010363385905238) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244303) (lf 999900283084193824) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 136348502523980) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802102669479) (lf 981883681256456244) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070935) (lf 6493992579054663139336) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 108864000081990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 83569326784536) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 1053959967663112250) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177963) (lf 792710507210866700) (lf 16175177963) (lf 16175177963))) (node (node (lf 385041) (lf 94567328743468) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 8043681221830785957916) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 9150566955237920948296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130745) (lf 8191120063133374562326) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931262867980292) (lf 9328918586) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 963864884700430380) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 1053968763756265568) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 7305703376888051138596) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 126452897726560) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 999913473465630800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1351813) (lf 864774700399067160) (lf 1351813) (lf 1351813)) (node (lf 15369281699) (lf 1035911484024815640) (lf 15369281699) (lf 15369281699)) (node (lf 1876101) (lf 7896107289032050409536) (lf 1876101) (lf 1876101)) (node (lf 1974385) (lf 101165404733460) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 864790088797028363) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 9150566931048665137180) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 117654187327564) (lf 5436465223) (lf 5436465223)) (node (lf 2105537) (lf 82470754910230) (lf 2105537) (lf 2105537))) (node (node (lf 118209782210711) (lf 981890281211904064) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 8634112148975479734316) (lf 12282405043) (lf 12282405043)) (node (lf 2040023) (lf 6051162634893771505672) (lf 2040023) (lf 2040023)) (node (lf 3211559) (lf 7674737338654227218470) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 1080992562758418538) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629402) (lf 981884780365316150) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542244) (lf 74774173515784) (lf 195719848542244) (lf 195719848542244)) (lf 3178845))) (node (node (node (lf 9740205143287027277830) (lf 810733704162213916) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 8633850931400998748188) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 963875879816708160) (lf 127007486173379) (lf 127007486173379)) (node (lf 974947) (lf 108863999754260) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1053941278180196404) (lf 5436088337) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 8043600165833586163756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 136347495694412) (lf 1712209) (lf 1712209)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 119856096297036) (lf 10268893321) (lf 10268893321)) (node (lf 103366241173668) (lf 900818886621462580) (lf 103366241173668) (lf 103366241173668)) (node (lf 122060489179290) (lf 6493929528659879837704) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 7674755355251759988778) (lf 3244337) (lf 3244337))) (node (node (lf 18143888220177) (lf 8043555118842196099096) (lf 18143888220177) (lf 18143888220177)) (node (lf 34638576148527) (lf 9150566945342316298294) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214755541699262988326) (lf 5682272791614206427148) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 864779649745649816) (lf 8633941001194523066392) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 1080973869248479290) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 7305649320498383061004) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 1080949681804935196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 1080949679992553500) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 1035937872303718472) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712130743) (lf 7674584207470803320854) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 114912791167120) (lf 1053962166686449754) (lf 114912791167120) (lf 114912791167120)) (node (lf 3178773) (lf 7674755349754201849888) (lf 3178773) (lf 3178773))) (node (node (lf 981871590588432522) (lf 117654187327499) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 135802505322663) (lf 1026919677798645812) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 7674593206973476683784) (lf 14967038159) (lf 14967038159)) (node (lf 3473729) (lf 114361558171728) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 9060319243) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 1080947480969445400) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 1080983764853276730) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 7674737324360576057356) (lf 16175177901) (lf 16175177901))) (node (node (lf 647179) (lf 94564442800139) (lf 647179) (lf 647179)) (node (lf 129204361732267) (lf 85768350040092) (lf 129204361732267) (lf 129204361732267)) (node (lf 981897982089117834) (lf 1080973869248675912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941693) (lf 891813891356016662) (lf 1941693) (lf 1941693))) (node (node (lf 47832447000599) (lf 126452897726522) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 8412697176895033917484) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419007622332438) (lf 1117021358502264928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293467) (lf 936838889426518052) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413228684) (lf 128652189450336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622839) (lf 864791190456238134) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 7674701293364533772296) (lf 15369789635) (lf 15369789635)) (lf 3244363))) (node (node (node (lf 319495) (lf 963853892201398296) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 8486529178191163850776) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 8486403099391829803072) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454063665) (lf 747685501624123412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695903) (lf 98965375254580) (lf 1695903) (lf 1695903)) (node (lf 1351106279510409228) (lf 1080949679992864796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1080981565829988428) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 828750302701420570) (lf 3162371) (lf 3162371))) (node (node (lf 7896026205551489900678) (lf 1116998269764829248) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 8043600170231632674868) (lf 12282388627) (lf 12282388627)) (node (lf 1646745) (lf 7674476113383164837896) (lf 1646745) (lf 1646745)) (node (lf 3326247) (lf 7010555475006696325162) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 6715317487938654404632) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 1053942375476985910) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 738667307118788620) (lf 15906676901) (lf 15906676901)) (lf 3318163))) (node (node (node (lf 13490069641) (lf 85765799510023) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912193109417990) (lf 8043591149838238384156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 8412697187890150195264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 108858631045140) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 94563100737580) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1117018059967332428) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 7674737332057157451802) (lf 3227913) (lf 3227913))) (node (node (lf 12416393353) (lf 125351037075463) (lf 12416393353) (lf 12416393353)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 794701) (lf 675614717875765256) (lf 794701) (lf 794701)) (node (lf 3424565) (lf 936849889374634032) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 7379508360984463310872) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 1080963973644025910) (lf 12953575599) (lf 12953575599)) (node (lf 135255434215590) (lf 675616916899020812) (lf 135255434215590) (lf 135255434215590)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 8043681219631762702360) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 6443073594) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545428901930) (lf 6494019602851450667020) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 94567060160556) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 8043645193033766928412) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646729) (lf 8043744296414825070664) (lf 1646729) (lf 1646729)) (node (lf 16577781975) (lf 7305658333195195957270) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029715) (lf 1080963975456096310) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446957) (lf 981879282807177260) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422724240) (lf 8855464095949909688410) (lf 131955422724240) (lf 131955422724240)) (node (lf 3162391) (lf 6494019616045590200356) (lf 3162391) (lf 3162391))) (node (node (lf 2214830107) (lf 119856096346202) (lf 2214830107) (lf 2214830107)) (node (lf 9076653869361651925142) (lf 1116991671688233012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 7305676339897124077576) (lf 6510338081) (lf 6510338081)) (node (lf 3162439) (lf 7674737351848366751806) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 702645114081869848) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 8486466127796380549144) (lf 55528894275619) (lf 55528894275619)) (node (lf 1859779) (lf 128649974775866) (lf 1859779) (lf 1859779)) (node (lf 62129856929871) (lf 792716001010696212) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81605370723245044590002182) (lf 1116987274648551468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 1080949679992700956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8855464086054305038408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577716415) (lf 855766399552307222) (lf 16577716415) (lf 16577716415))) (node (node (lf 84023517438318590189256710) (lf 131950455947322) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174817457) (lf 9150566939844758159404) (lf 16174817457) (lf 16174817457)) (node (lf 16577650887) (lf 8855491123045232099428) (lf 16577650887) (lf 16577650887)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 136348502524000) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 8043681236124437119030) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 891787499989942280) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 1368199) (lf 83569326358539) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 6715389547731715719196) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 981890277923455040) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057660081) (lf 936836688792256532) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 98962489376775) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125925) (lf 9150666010240467468316) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1035947767908483148) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 6272631660065350516762) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 109960223260744) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856916) (lf 98961147248692) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794139) (lf 792708304429285384) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 792726999885283370) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 7895909108658213191704) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 963870382258569270) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 101164465160204) (lf 61029942616103) (lf 61029942616103)) (lf 3514795))) (node (node (node (lf 106507) (lf 864776899690758172) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 7896026204447548293148) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1035933474257371200) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 7305604289999667413014) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 864791193073483830) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 1053936877918699564) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418129) (lf 1080992560946430028) (lf 62127843418129) (lf 62127843418129)) (node (lf 3178765) (lf 747685506053357600) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 126452897726540) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437512780695877238806) (lf 981883680853688372) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 693629116385280008) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 936845486496284720) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 7379517368183718068248) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 8855464076158700388406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108012517094375590) (lf 6493947545257412608012) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260783))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 106113677910173) (lf 83569326637080) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 109956263641146) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454243913) (lf 6272613637970259607564) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1269899) (lf 963856091224653852) (lf 1269899) (lf 1269899)) (node (lf 11879637157) (lf 8855256896282189807644) (lf 11879637157) (lf 11879637157)) (node (lf 1477237857751474246) (lf 8634103152771341254720) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 8121147447) (lf 828750302432985110) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 963870384875814966) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 864785692898099244) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1035945568885276758) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326221) (lf 792721502729797664) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 131950455947340) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091751) (lf 1080962874132234292) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 7674566185375712411656) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 936857586492899398) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 8855337958876459368472) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 136347495530554) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129758144315562) (lf 765688909849247756) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 774704907278172292) (lf 900814492802809900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 8412697192288196706376) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161192) (lf 828755799991205910) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83417800140907063963435012) (lf 9060319290) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 1080958476085723180) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470535) (lf 1053967664244621408) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326231) (lf 765702103586127908) (lf 3326231) (lf 3326231))) (node (node (lf 2214830093) (lf 125353386082400) (lf 2214830093) (lf 2214830093)) (node (lf 12416639157) (lf 100062001053750) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 855785093397463048) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 936857581526843462) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 819738704125280280) (lf 1122437) (lf 1122437)) (node (lf 10773348923200854310916) (lf 8855419023669752184856) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1876163) (lf 1080989262411497530) (lf 1876163) (lf 1876163)) (node (lf 13503521126143666798638) (lf 738675003700232212) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695889) (lf 98965106671668) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8486484144393913319452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104460) (lf 8855491107652069310536) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16510599358) (lf 891795196973989910) (lf 16510599358) (lf 16510599358))) (node (node (lf 100615985504407) (lf 105562176585792) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 1116987273641721900) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 630578715964833800) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260709) (lf 999900283486847014) (lf 3260709) (lf 3260709))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 9150449853405433594008) (lf 8855337975369133785142) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 195720049893474) (lf 936823496263729160) (lf 195720049893474) (lf 195720049893474)) (lf 3408215))) (node (node (node (lf 79791760533807327459983364) (lf 1053925885017407512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 8043555121041219354652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 1080969471202000960) (lf 127007083520195) (lf 127007083520195)) (node (lf 1153054011597390000) (lf 792726996127137812) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 126450683084876) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 828755800259641370) (lf 3449251) (lf 3449251))) (node (node (lf 88520954929289) (lf 1117002667811340360) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571364) (lf 8043645206227906461748) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14899962010) (lf 5903633718300100444168) (lf 14899962010) (lf 14899962010)) (node (lf 3522861) (lf 7453340383171314171946) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 9150287705672744402968) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 8412697182392592056374) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 999876089398591500) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 106113677861009) (lf 7896071238244798824472) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389105) (lf 1026930672914726970) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738633) (lf 720652913172807692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217805837) (lf 1026906486007955484) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 85768349892636) (lf 11879637129) (lf 11879637129)) (node (lf 1646791) (lf 981894675969966152) (lf 1646791) (lf 1646791)) (node (lf 2040055) (lf 720658411133599766) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 100064887046198) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 7896107278036934131756) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595529) (lf 8634112172065223917654) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260687) (lf 101165808025632) (lf 3260687) (lf 3260687))) (node (node (lf 711654513434574986) (lf 136347495530507) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015642841255) (lf 8412697181293080428596) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099679) (lf 738665112659066888) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375425) (lf 936859785516154954) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1026904284635693080) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933327044768) (lf 119853210615866) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726117) (lf 891813890684928012) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 963864887586111532) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 900805693824106524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 1026930672914923592) (lf 129206509461699) (lf 129206509461699)) (node (lf 140754200477880) (lf 7674638250666331865110) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 125353386082362) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 8412679162496524402732) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907479) (lf 1080990361923141728) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195163) (lf 792723701350400036) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 126450683084811) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288719513) (lf 864791189114060854) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181459523) (lf 101164197412872) (lf 7181459523) (lf 7181459523)) (node (lf 3490121) (lf 114356592115792) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 900803497418096664) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1053925882802733080) (lf 125905692565667) (lf 125905692565667)) (node (lf 125357748928644) (lf 8043681241621995257920) (lf 125357748928644) (lf 125357748928644)) (node (lf 62129856913489) (lf 891797393312530452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302663) (lf 900818890580885556) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458404) (lf 1026906483659112476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1026938369496236108) (lf 6376005711) (lf 6376005711)) (node (lf 17249018097) (lf 6051252716781923729434) (lf 17249018097) (lf 17249018097))) (node (node (lf 6715326495144419672198) (lf 105562445185088) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 7379517383576880857140) (lf 12148170915) (lf 12148170915)) (node (lf 1761433) (lf 6272523563778688778248) (lf 1761433) (lf 1761433)) (node (lf 3227943) (lf 891803992664358950) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814563866) (lf 100062001201206) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 195720049893412) (lf 675616911396077580) (lf 195720049893412) (lf 195720049893412)) (lf 3342685))) (node (node (node (lf 10268778629) (lf 819740897712504839) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 8855211860285916020764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 8412679173491640680512) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 114361557975060) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1080962875676033076) (lf 5436219409) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 819749696624312364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843434573) (lf 1035953265466703948) (lf 62127843434573) (lf 62127843434573)) (node (lf 3383707) (lf 765696606027989018) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 9060483148) (lf 12416393367) (lf 12416393367)) (node (lf 103366442524836) (lf 7896107282434980642868) (lf 103366442524836) (lf 103366442524836)) (node (lf 794715) (lf 828744803935240200) (lf 794715) (lf 794715)) (node (lf 3309873) (lf 909820590197129258) (lf 3309873) (lf 3309873))) (node (node (lf 35736342732825) (lf 774702705234247704) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148511) (lf 1026920777310273590) (lf 34638576148511) (lf 34638576148511)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 8855301930079440338968) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197744801) (lf 1117002666804314170) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076604459) (lf 738667311682322444) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 86321394720901) (lf 1116978478555529244) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416491657) (lf 7379562406379015110684) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 1053952271081635912) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 738672809240461334) (lf 2023655) (lf 2023655))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 855780697969082534) (lf 8486403088396713525292) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1080978823360086160) (lf 1080983764853325914) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195157) (lf 936836690403262496) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 1035945571099918422) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 1035926877187604532) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038111) (lf 747672311913824264) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 114361558220880) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 117656804573195) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1116976278525280280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570617411) (lf 1117012562409111610) (lf 5570617411) (lf 5570617411)) (node (lf 15906676909) (lf 891789699013197836) (lf 15906676909) (lf 15906676909))) (node (node (lf 385055) (lf 94567328907308) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 1026906483658948636) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576127045770) (lf 1117002666804510792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17181802684) (lf 936849887629803542) (lf 17181802684) (lf 17181802684))) (node (node (lf 47832446984211) (lf 128651921014842) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686381) (lf 8486484153190006341676) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248573974) (lf 1117024657037197408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326235) (lf 6494019617145101828134) (lf 3326235) (lf 3326235))) (node (node (lf 103364630364300) (lf 131950455947360) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953526453) (lf 8412580088802280210486) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 7453376393276635529224) (lf 15369789603) (lf 15369789603)) (lf 3260747))) (node (node (node (lf 581639) (lf 981868290979348504) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 8634112137980363456536) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 8855337980866691924032) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657386792662138960) (lf 765699900402040852) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695919) (lf 963869285364187188) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 1116978477548699676) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1117010363385823308) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 7305631313796454940698) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551422750854) (lf 109960223096904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 819754094670823476) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2039961) (lf 630578721601978376) (lf 2039961) (lf 2039961)) (node (lf 3162411) (lf 7305703380186586021930) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 7084252369413516525592) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 1080963973643862070) (lf 12953559197) (lf 12953559197)) (node (lf 129757741858980) (lf 747674506507747340) (lf 129757741858980) (lf 129757741858980)) (lf 3342687))) (node (node (node (lf 13490135177) (lf 85770967138332) (lf 13490135177) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 810733701276532764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 8855419045659984740416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1666396739890462770) (lf 114356189265940) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 100064618299446) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 981879282807029804) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 1053968763756265548) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260681) (lf 936833391868379162) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635278472) (lf 125353386082380) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 794653) (lf 5903651732698609958920) (lf 794653) (lf 794653)) (node (lf 3473717) (lf 101166881767472) (lf 3473717) (lf 3473717))) (node (node (lf 35736342700049) (lf 810731500911099928) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575583) (lf 1116992771199860790) (lf 12953575583) (lf 12953575583)) (node (lf 127008761233574) (lf 5903651734897633214476) (lf 127008761233574) (lf 127008761233574)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 900803494800850968) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 125351037075514) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630361895557480490) (lf 7010528436916257636364) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 94561892663307) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 864776896805077020) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027399305) (lf 963880277863219272) (lf 14027399305) (lf 14027399305)) (node (lf 16577781943) (lf 7674593214670058078230) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465171) (lf 1116992772206690358) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695672337) (lf 94564443062316) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 9150612001129799385178) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 7010528450110397169700) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1026940571136852058) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076626847213796245654) (lf 8486529193584326639668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 7674611221371986198536) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 891817186803892286) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 774702707851493400) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 8634040080386325397528) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624729795) (lf 131948912312378) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929839) (lf 101165136265236) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187979) (lf 1116987274916986924) (lf 1187979) (lf 1187979)) (node (lf 1053937981860438154) (lf 1116978477548535836) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436448843) (lf 9150611991234194735176) (lf 5436448843) (lf 5436448843)) (node (lf 17181884638) (lf 7453376400973216923670) (lf 17181884638) (lf 17181884638))) (node (node (lf 84023517546408279848181766) (lf 131948912001035) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174686353) (lf 1026915279752134700) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 9150639028225121796196) (lf 14430036119) (lf 14430036119)) (node (lf 3244321) (lf 855785095410728998) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 136347495694347) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 900819987475267638) (lf 16711622837) (lf 16711622837)) (node (lf 15772442819) (lf 891787500392595464) (lf 15772442819) (lf 15772442819)) (lf 3178833))) (node (node (node (lf 1630343) (lf 83572212629528) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 774704901707366428) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 105559559340096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141303419117745) (lf 87967909806100) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731789) (lf 98965106982964) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 7379508371979579588652) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1053962166686400588) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 6493992588950267789338) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 109957605818379) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347742228) (lf 981883680853540916) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107521051) (lf 101164196724744) (lf 6107521051) (lf 6107521051)) (node (lf 3309867) (lf 792727000287936554) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 702645111196188696) (lf 14966579355) (lf 14966579355)) (node (lf 864795044384964764) (lf 8412679167994082541622) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 57731273252903) (lf 855760899175251980) (lf 57731273252903) (lf 57731273252903)) (lf 3375461))) (node (node (node (lf 221195) (lf 900805696441352220) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 8043600157037493141532) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 1053947873035288640) (lf 57729796874311) (lf 57729796874311)) (node (lf 16510632114) (lf 6051252714582900473878) (lf 16510632114) (lf 16510632114))) (node (node (lf 11879587985) (lf 864791188308672523) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 1116987273641410604) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1117021358502264908) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195149) (lf 7453250305681208459296) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 126450682920971) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503480342) (lf 98962489573428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 6125039683181291503624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 891817192172601406) (lf 3424567) (lf 3424567))) (node (node (lf 87045020344130017658339344) (lf 819738700165857304) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1581121) (lf 105558217064506) (lf 1581121) (lf 1581121)) (node (lf 62129454243941) (lf 828747003226963980) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 88521223381137) (lf 1026904284635545624) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691421881) (lf 963880277192015930) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755017) (lf 828750301761896460) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1400971) (lf 963856091493089308) (lf 1400971) (lf 1400971)) (node (lf 12416508069) (lf 900805692213379100) (lf 12416508069) (lf 12416508069)) (node (lf 1477237857281687560) (lf 8855464081656258527296) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7986798679) (lf 7305631311597431685142) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 1053959967663194198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162383) (lf 891813892027105312) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 131950724382796) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091735) (lf 1116991671688069172) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913148743045081579550) (lf 720650714149552136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473723) (lf 999907981276201030) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 963853888912982040) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 117654187327546) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062978719843958954) (lf 7010555458514021908492) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 139275) (lf 94567060308012) (lf 139275) (lf 139275)) (node (lf 58827831877675) (lf 900805692481929244) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 8486484168583169130568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 25233924214) (lf 7453250300183650320406) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182728842672787832836) (lf 5100748811) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 1116987273641558060) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 1080989262411497568) (lf 52232641470487) (lf 52232641470487)) (node (lf 3408153) (lf 765702103988781092) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 125351037239307) (lf 88521223397517) (lf 88521223397517)) (node (lf 101717107974297) (lf 1026920777309962294) (lf 101717107974297) (lf 101717107974297)) (node (lf 7181475939) (lf 891813890416492552) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 999907975907491910) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 83571943882776) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 9150566928849641881624) (lf 11611185315) (lf 11611185315)) (node (lf 1876169) (lf 1053968763756265530) (lf 1876169) (lf 1876169)) (node (lf 13503521126143398363182) (lf 765696601867108372) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302667) (lf 98959939239947) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 8634058096983858167836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (node (lf 2105593) (lf 7674755344256643710998) (lf 2105593) (lf 2105593))) (node (node (lf 118209782161559) (lf 105562445021248) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959857203) (lf 8634103141776224976940) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553853078) (lf 5682227753418909384712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309861) (lf 101166210678822) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 1080990363466727526) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727339044) (lf 936823496666382344) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424599))) (node (node (node (lf 9740205138888510980100) (lf 1080947482513244184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 774704904257503260) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1116998268757835840) (lf 127007486189767) (lf 127007486189767)) (node (lf 140753663295664) (lf 909820588183601172) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 5435957257) (lf 1026919680415924276) (lf 5435957257) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 7379517379178834346028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972615) (lf 128649974775884) (lf 14966972615) (lf 14966972615)) (node (lf 3482023) (lf 7010528444612839030810) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349911) (lf 117656804573260) (lf 101715631349911) (lf 101715631349911)) (node (lf 103366442524850) (lf 864790090944610356) (lf 103366442524850) (lf 103366442524850)) (node (lf 122060489179290) (lf 6124994647185017716744) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 7674701312056231444522) (lf 3178801) (lf 3178801))) (node (node (lf 53328528793625) (lf 7379472332187444281368) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356211759) (lf 8486484158687564480566) (lf 35738356211759) (lf 35738356211759)) (node (lf 108203214782563847118798918) (lf 76972793430028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 8043645190834743672856) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691389089) (lf 1035937872303685690) (lf 106115691389089) (lf 106115691389089)) (node (lf 66528037642313) (lf 6272631652368769122316) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 1026906483658801180) (lf 12416508041) (lf 12416508041)) (node (lf 13490512009) (lf 109957605851208) (lf 13490512009) (lf 13490512009)) (node (lf 16712130791) (lf 6272631657866327261206) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1026920779659116598) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8043681230626878980140) (lf 11745452199) (lf 11745452199)) (node (lf 132505178546321) (lf 1026940568519573594) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293455) (lf 7674737335355692335136) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 136348770959436) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015642841239) (lf 8486484157588052852788) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 828753600028393480) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 111063023288394) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 83571943604235) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1035911484024651800) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 1026940568519524410) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906726061) (lf 909828289194442764) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 981879286095626284) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 9150485866255372320796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 1035937872303882312) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105581) (lf 792716004769005590) (lf 2105581) (lf 2105581))) (node (node (lf 30238650343447) (lf 125351036928011) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 8634040091381441675308) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672326) (lf 1117019159478976608) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 87971467575436) (lf 128651921014880) (lf 87971467575436) (lf 87971467575436)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 101164197462024) (lf 15504023779) (lf 15504023779)) (lf 3162443))) (node (node (node (lf 73735) (lf 900803497686532120) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 1080947480969609240) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 900825485033406528) (lf 1630279) (lf 1630279)) (node (lf 62129856913457) (lf 936833390257324052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 98965106819124) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 1035913683048071196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1035945568885194828) (lf 7449747535) (lf 7449747535)) (node (lf 17249018049) (lf 6272613645666841002010) (lf 17249018049) (lf 17249018049))) (node (node (lf 7895918115861830975622) (lf 1035933476472012864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 819754093328646196) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 6493884492663606050824) (lf 16711868617) (lf 16711868617)) (node (lf 3260711) (lf 936839988938145830) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550798358) (lf 1117024658043895920) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1414162721943142426) (lf 1026920777310109750) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676963) (lf 693631310173995020) (lf 15906676963) (lf 15906676963)) (lf 3244383))) (node (node (node (lf 13490004101) (lf 819740903148535836) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 9150359765465805717532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 8634040102376557953088) (lf 127008023109831) (lf 127008023109831)) (node (lf 811091) (lf 12348882964) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1080962874132037643) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 8633895976193365557292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 1053967664244621388) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178761) (lf 765696606430642202) (lf 3178761) (lf 3178761))) (node (node (lf 10805780617) (lf 6443073547) (lf 10805780617) (lf 10805780617)) (node (lf 1499191) (lf 900818887963639860) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 7305586267904576503816) (lf 745549) (lf 745549)) (node (lf 3375413) (lf 936842187961401386) (lf 3375413) (lf 3375413))) (node (node (lf 53328528777241) (lf 8412490000317058220056) (lf 53328528777241) (lf 53328528777241)) (node (lf 96111964126363120197550110) (lf 1035927976699232310) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805189808295) (lf 6272568601973985820684) (lf 135805189808295) (lf 135805189808295)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 9150449835259330035736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557171377) (lf 117653516156986) (lf 106115557171377) (lf 106115557171377)) (node (lf 1630363545429098570) (lf 6272640659568023879692) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95117487743109) (lf 1116978478823964700) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589961) (lf 864776895462899740) (lf 12416589961) (lf 12416589961)) (node (lf 1712329) (lf 1080973869248512072) (lf 1712329) (lf 1712329)) (node (lf 2023639) (lf 6494001593950499291158) (lf 2023639) (lf 2023639))) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 9150485875051465343020) (lf 1450033) (lf 1450033)) (node (lf 131955422773392) (lf 1117012562409160794) (lf 131955422773392) (lf 131955422773392)) (node (lf 3227925) (lf 936836690805915680) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1117010364392734806) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 1053941275965521972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1004422578034032798) (lf 747672312316477448) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522881) (lf 122058139566174) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 9060483083) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 963853889584152600) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 125351037239354) (lf 1630403) (lf 1630403)) (node (lf 1080994218402152620) (lf 936825695286984716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 647199) (lf 1053936877918584843) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 1035913683047907356) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053962173398212746) (lf 8486529204579442917448) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17249001663) (lf 999900282413105174) (lf 17249001663) (lf 17249001663))) (node (node (lf 47832447049751) (lf 128649974464523) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 8634058105779951190060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 8855473108646722584676) (lf 14967038151) (lf 14967038151)) (node (lf 3490079) (lf 828755801064947750) (lf 3490079) (lf 3490079))) (node (node (lf 103364831715468) (lf 131948912312331) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115288703129) (lf 900819986133090358) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772475619) (lf 7674737322161552801800) (lf 15772475619) (lf 15772475619)) (lf 3342667))) (node (node (node (lf 1122439) (lf 83569326358535) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 9150638986443679940632) (lf 12148056197) (lf 12148056197)) (node (lf 56630687883331) (lf 9150485886046581620800) (lf 56630687883331) (lf 56630687883331)) (node (lf 1657386792662138928) (lf 101165807435796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7600842271574581133446) (lf 981883683873701940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 8634103132980131954716) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 119853210615884) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 963880277192015879) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 693629111150739464) (lf 16711753881) (lf 16711753881)) (node (lf 3195179) (lf 7453277332776530870314) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 7379400274593406222360) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 1116992771199696950) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 765688905285664780) (lf 1892455) (lf 1892455)) (lf 3440993))) (node (node (node (lf 7379382255801213173892) (lf 85771235573788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 7379517370382741323804) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 9150566950839874437184) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023651) (lf 6051225692985136201750) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 100059450884107) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 94564442914860) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 1080990361923141708) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293449) (lf 738678306798600224) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 125351037075467) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 9150485879449511854132) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 630813) (lf 7305604282303086018568) (lf 630813) (lf 630813)) (node (lf 3522869) (lf 7674737344151785357360) (lf 3522869) (lf 3522869))) (node (node (lf 53328528744465) (lf 810731502253277208) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292335) (lf 8486529194683838267446) (lf 12819292335) (lf 12819292335)) (node (lf 1108012517094375590) (lf 6051225687487578062860) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 8412616101106624823320) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 126450682921018) (lf 141300197695665) (lf 141300197695665)) (node (lf 129207851638955) (lf 7305676342096147333132) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 702640716170477700) (lf 94567328596012) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101166211170440) (lf 8486367050803601473564) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 8412679177889687191624) (lf 1663051) (lf 1663051)) (node (lf 16577650871) (lf 747680008495218710) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 105557411708939) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446929) (lf 1026915279751970860) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151171) (lf 8634112174264247173210) (lf 5839151171) (lf 5839151171)) (node (lf 3227927) (lf 7305676355290286866468) (lf 3227927) (lf 3227927))) (node (node (lf 1946378261) (lf 1053962168901124186) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651826838) (lf 8855473082258443518004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223393) (lf 7305703361494888349704) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 7674755370644922777670) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 774702708119928856) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 9150548914451132366872) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 136347495694394) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833839) (lf 891795194289242132) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 819754097288069172) (lf 1187975) (lf 1187975)) (node (lf 1053936882281627786) (lf 8043744272225569259548) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388921869) (lf 8634112164368642523208) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181884606) (lf 7674737329858134196246) (lf 17181884606) (lf 17181884606))) (node (node (lf 84023517546408279781031942) (lf 131950724382778) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607889) (lf 1035922479141093420) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577650839) (lf 9150666049822886068324) (lf 16577650839) (lf 16577650839)) (node (lf 3277089) (lf 891813892429758502) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 136348770959456) (lf 4228128799) (lf 4228128799)) (node (lf 12953526425) (lf 8412616117599299239990) (lf 12953526425) (lf 12953526425)) (node (lf 15772442787) (lf 7674755336560062316552) (lf 15772442787) (lf 15772442787)) (lf 3244369))) (node (node (node (lf 1122313) (lf 1026904286984699928) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 1026926274868248640) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140753663525072) (lf 765702099425329172) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 3288473613) (lf 98962489376779) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 810742496027377708) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1080983764853276748) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 6272640667264605274138) (lf 3293443) (lf 3293443))) (node (node (lf 18143619751945) (lf 1026930675263766600) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447603) (lf 98962489425972) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909840411) (lf 891787497707831304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 891813892698193962) (lf 3391789) (lf 3391789))) (node (node (lf 12819095703) (lf 8486204919017992585240) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 891789696731086860) (lf 61029808365639) (lf 61029808365639)) (lf 3391845))) (node (node (node (lf 352267) (lf 85770967285788) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 819740900531290140) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 1080969471202164800) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 6125039690877872898070) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 53331750363153) (lf 1117024657037197388) (lf 53331750363153) (lf 53331750363153)) (node (lf 3244301) (lf 765699904562872352) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 128651921014860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015777091763) (lf 1026919677798481972) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690001999) (lf 6272613635771236352008) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522871) (lf 936853188446388286) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 819738701508034584) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356162593) (lf 981890277923356730) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 7305604284502109274124) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p35912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109621686b108491ede3c587b68e57209c395470385ee037c81c82c70e05444603d80df059600f4047510f820e056409c510d810a077487e510b83a6035a884c14102311266022849884df014c137470d8e1a02ea883c2c3220b0104077905aa207014c1b99060a203040487fc4df01ad43f608090fb89c2035a87cc749012543de19580d6a1eb0cb406b47198ffa1c62879c6510a0d43c63cd86eea1df20343cc8797080943b61d88398a16f42dc10050d78866435a830d061017543ae17e9038a1cf1e743d8c8290f61418e043830901ad1c1e02780bb0e0e209c3778067000a20423cfc0bb20c604ea385c0bb0e0e1c2c41388170dde1e7c873845a8977022425d50e980b60c2c06b50e3838a01f487150e7800e019a872c3732099438e08783732121438601a8092a1bf039426890d4a1bb013c23f845c8e231c4405d50db81761c1c41386ef00cd4366027815d0275435e30a84aa83fb0f840fe4fd58b3a3f5286ac4810db7013c36d503d8e0e02ea408d03d04dd1d4641588110ce91c0e04787030ea1433e02790cea1a71bcc3b550d181c601ae027806aa19f00e403150cd82ba038c17b904ca197013c81950c987fe0c92863c59d0a154136027906f0fa61d44136800f000a4132837c04f0dee1c8c8375061a0c209ca862d0650e5d413e00a80bb209e1b5a3aec7d30eb91e9602c81e10a72053a1f7c1c500fa0fba3c4c78b0f490fbe1f7817f0f121f4c39947498e9202ea861c709017541461e380bb20a205fa7eac0bb0a163f5438350c1a03a101285fd09503f942f637986fea177043c09c42ad878e0ab285cc07f05591e0e4158782a16f419439e50b58ffa1d6a859c75d0e071f4c3815083810603cc16f9082a03b20743c846e18dc21f023c0d01d0f01207640f881c8e1f1c3c05d50b1868e0d6a3c6c4010f1a1e02857c7c306b142b61a38358a1571ddc3cc90a9904a3efa853c3590eee1e6441286a6a14b17fc7e250a38e2a20a437850a1868e0f2c84fc781105a206435246e381de1b8a84ec05903be0e1c0a6509b81ee083a846c3472119426615780bb209e1d5a3aac8270ea9425e11085e504e91d3640b874ca12b1cf4379c8170de542160299084a12705740fe509180a202ec831813ea11f1d9c192508d86b208bc1e5508b905a1e02844c7c30d49421e3ab906d0645421601b8062a05740ac35246fd90521bf281ad0350645410633a90410fb9420e023809ca0eb01fc029822120ea0abc840c74b20ff20a43ab5061a0c21d3283ec05320e912de04484b6a0bb06ec0cc80bb01221d2638388270df51b8e041804101391b8605d86e30e211b563a487510daa1b8437787a320b941ee38580ba8db702ec383870b0daa1b6c377879f20bb41740335079902e1e7a83bc7510fa61e8a83ac22104dd028616180a0a0e710cc2958460a0e303fc10b506f80c6000c09c506d90521da2835c08920d3137406b5067a0c602ea82fd05f0175419640b871ea0c71c7c830c8170e15417e3868fe502711db6370876ca0bb001c22e505b8106028238dc8270e354166028803901c60574819c063017640cc37750578ffa1cc204fc083013d41268248748a0ab070c09c5053904e1d22396c8290e591e6e413879aa0a31cb4827c8290e11063e042818e8e431c843fe874ea09b04e4031904b8e36412641386eea08f07f409290458e76410e4148714a08320b4407503b810e40ea81fc6e10ea11fc641587f0a07b1d4405d86e10e1d40ee18882bc832702140c95039844209b20c9c113032540de190903581761d9c819c8270e0d20261d986ac8dcf1b9c4045013810a064a3bfc6c90d7d1bae375877e845f404c3c0422d845a08bc33e4147828e0e72818c6810c0e1a8a804d0090f0140be1a3902d8d4e40ae1ad87c390361dc641587708dcb2074372879108011bb63e186ed10321a9a814c3170801409e34384550a5d40961a58366a0471b343565021845200c23c6c6ed0f19407e0fc8402a03b1bb43c68402a037100c80cc379202f1e343bcc82d0ef1405610381b08ee71dcc20186e50f21404e416876ea0230d141ad500f82660de2806cb3d0ae62c7a805c57514d11ca634686be8dd31ba43945009905a2062803c82d0f85401640f8772a0070cfc19780d6a00300ac01685c09fff1a2c09985309ffb0c4415c41f5863e07d420247d7861e0aea28dc81d103e1f5a288c511018a146a7fdc6c70d590b6611282d905713fe62a181189fa710f47e94ff78112138c21e84ba9feb0ed47f9c3d106c93fc67f88ff30bfa182467c4ff399fe17fc67b4ff199e633c43018cec9fdf0c8c7f6c749104e1d9a7f5c6cb07a61ad27f4c0c501a608427f3c7a11fcb1ff43904fe38196033c0184229844e08a433e4fe180ba138c2384fdf81ee074c0b2820e9fbb13847edc1d70b2d086607b805702de126c03b4213843203041094fd989c214627ebc0fd06813f5641387bc9fa7022427184b29f9f022421c8fce9fa3137c02e848b086e11ca24cc05701f6126403b4fcf89ba12ca7e6c4df092611c2127c263049e00c27e5c3db0d693f261ea86b49f8f08ac15c4fc58d4a171c7e1c81b0fbf20ac3ef4fc18d061a9a7dfc6850d4d3ef6353866d06b13eee18d86589f730d241f083c89f6f08ac18782829f6b13d47d74fb386360b327d8c4f709fa33aa7d7c4550909) (ReplayFast.packedGroup 6 0x477e3c29005216147762d886208a37146c35351db8da20cec21751d990361a9a8ebc6d10d6947562da85b30061474e80e8402935b0acc1fd497d92fa26b28e8c5b10ba9473e1a383cea38f020403f91c692fb15cc4be51cd876a0db28e5c81d0fe547261988426a38f169c30e51c58d2e1b123d1c0530f4641e481f907b001609ba8e1c08109aa1f6a8e0c08301e2035a8dfc437091a11c28dec0f52377012404f51b98dfa1e728dbc433090246d622e91b3a1e2019a8d8c1d701fe43ea8d7c0510a56204c7f3813ea35b1c6c37d51ab8b6e18828d4d0f100c916262c48562a34f0764089818ca34b19342ec8642a347045c0c651a187fe06fc85f519f83920dcc09c519d8a7205528a4c4370a8645228a8c62d22a1466e2b1818ea10f0b1410f9086a3331bbc03351978092416a8cac1d30826085a8c9c1d5042d42ee2df90baa323170433e518f8d321af221fc43f0cf946363c4845aa0a301fc17f9050a3170f641b25049a09209ba38fc3730e3e1c841365189a0a61c4a8c3c373020e43ac3908138a30b05c410b441b8846106c35a51838d921ad28c0c57d03fd45fe824826ca0ef19dc3564271a0ee09c28bec34b06c945ee2738478a2f313343ed5177886e14f48a14417882e1ad28bad0bd012145ce0f0814ca2e3059c107516f881a0fea8b6c017013d45ae3158624a2170cc4371465d80b2442a32dc65d0cb61ad28b4c30120f5459e06a8512a2cb1b2c35f516383c60fea8b0c713024d457e1e381c502fd457618681e321f91d0e10f82af0e8609128adc5b70c4d45660a7802d08e11cee0ff80910dfa1cea8abc26f002611728aac2f70bb6193c321515389ce150c23b51518b62189a83bd07708bd453e0478125229b1c5c37f514b8e4209ca84ad09503fd45262738470a26f44dc0925147812215cc0ff5145868e0f228a1c4df08e145061ac87710f1e100289fc4df0a25104620886b4a27b14dc238513b805e113289cc00708b53fbe17b85db0c9e3fbc13751378e361c4a89ac52b027d44ce35c86b4a18b04ec8628180a26314e40a9512f886e11e2896c36f07f544ae2b68180a253148c2eb8478a24f08a413251258de6019a891c43708e544860ca8126a22b00dc88a511f8e6e1dba88ec0d507f5446e34b86bc9f8b18bc17442eb8b4a3f12173c2eb0d660b9a843c2f5210e0aba171c04701e20b8c88cc1ad0139443e078905a8f9700ac08a836704c91f263e487caa2030ff41fd50f98de601aa871c6f300c543860dd8197006e42fa86fc037222a018a86ec62f05d9436621d867ca1af071c3ed50cd808e0b9482d47438e861d62864c0ff0a254286850814ea18f057482a50a18d3e0e6284bc53d08e10e7e3a6826c872f0e5c33c839e814302841915075a0ee117205dc1cb01751c0e03d8702a0e701ec87c481180a62042830c05320c1417634290a0a0b3037482e503d8102437a36ac0550da920b60de9058855b01fc156482b899a431a414c2f92191209e04090d6903f136c2c348178606438a40ac055212d204e2699072901f06f4887480b80ba4402400c1bd21b11ffe0de90cc8ffb132c86e47f780f643823fac2fd20e9019e027806680c7013c0314069809e01a2032c04f00c905fe03e817e84db014c136409380f6024a157c07f055d060603e8180830701f40c1445d80aa1172047c07b011d12a604084a888b7015422d446180aa118222fc05508bd09c6029827084eb014c13a427380a609ca09fc051027d04ee028813a827b014409e413980a204e2253c081094d024603d8090856301fc15844ab810212aa3e3c81f0f8d1ea640f87a88efb207c3be47e1903e1f823dcc82b0f711d7e415875e8db3205c36c4743902e1d0a38bc8170e2d1f6e413903c8da7209c36947af904e1fda3ccc8270f5d1e5e3cc87968eef1e643bb47658f321d920e7c7db039d1f663ed87d88f931f6c3e447bb8fb61eea3d6c7db0f591fbe40587f48fd7202c3f547ab90161eaa3f1c80b0fc51cde41687368fd320b43f7478b905a1fa236fc78b0dbd1fb63c588008fab1e2c3ea47c18f161f023e9c7d30ffd1f463e987ec8e8f1f4c3a347cd8ffa1f4239fc7fd0e7d1b5e41486d68e8320a43a04675902a19d23e5c8130ce91cde40786748af31f2c2bc46df8f9a15e20e7c737039d005636f80148dbb1b7400a46d98db2005236bc6d700291b4e3698014a17f038c02790bea1d7014c8755055821e014482a47d7810e1f5a7fec0871ff90b6604382d89f9b01747e6511781fe3f62259c0890965029604180a4896b022425a44b9811212e2141c05b05050b0604382c08573021c15c42bb810e0aea15ec08705793f1e0438fc6857f021c15f447380ba11ca0a6c0590299054e02c815282ab01640aa407780ae01da04ec0830139028e04180a282a301640a8414f80b2053a0c6c08503190646042819088eb017423a447780ba11da238c05d08e13f8621e8fe08433011410c4fb780b63eda88ac6f10e2b20a438a8126a22701640e98167029942fe85f8062a17716f4018476390161d8a842c0e5210942d602c81d302ca0532836c2f901d20ffc1904757a0da1d5a38fc1c500a60dcc85d4709808203bc04f40a18106028205dc7590eae205c414871f0e1202ec09d503983ae084223cc05d08f1160624885188177160405d47318d921b0a216d0b50e61)) (q (ReplayFast.packedGroup 6 0x1b3a6b4c5b10566188a4d9c5a723fa185a4cfc34f06d524c631c85ab0c2d029602480a492370224043915a922f1f8440349138d1e1b3e36786ac921b169c2e38907a3ea1f9a12fc083010e18d412f82ee91f309441b648f1a092019a475c6950efd239e1ef86be919313dc32a4567811202142b348b58d1e1ab2444c433209d210e421888924f6230a444d27b110722242b78882915f18ac945486b847e42b2432ce571c9606646ed483b87824a6441d886b10ca49ec457856d116921961988864918715dc2b8896a90cb241c1e98083010e0bb4173862f0c6a08dc461891b076a219447848c3846e0ed446186a710361f7c3b890ad11d64a2447348c38cd61a144618913215a182444fc5c710ef1f8c3ba486b90760f0494c8083010e23e444f8685120e24fc435881b0d4a1824198893104aa0b9a435c83b113e23e443588770ee22322483c3d30106021c19b929091930efc1da88491192223e1a2811f06b521ae1e98861810602140da483b87824a6441d88f9077e0ed442488c9068a210c43b811f21560d6a421c083010a0f540da483b87824a649428083010e02141da883b07aa49dc20e840f1086223c4358860911f243493d856d120d21ae1da83d524ee10742078843019202240418079010e00a44358917111e267c1658def06e6385a4cfcea306e63cd2447c283051e223a48bc083010e3d4c1658e1c911f175c0e283eb111e38846f78e1b1c46353402880e51c4a193c443488f8bae0b2c01e8ea31b323d6c7ab805101b63d748e188870dde183c033488789aa191c3e9870e90d70ed41ea9277083a103c42183fd0112020c043886b1e3a3a3c7078f211e3607141f5805101be3c94793864f2386423a435c86b21521ddc856857311a521ae044808705860064014826522a20a1c1ea9277081e25c493d89b290870b0c04480830032021c01482a710d60f1c71388431c2121ae15382c30112006404380291bf63b74421c26522a2245c43288ea90770efc421883a90c337e473c8ee31dce0dcc1658edf050e3b6a42ad0052159210e06380bd042120ee1df83b507824a649428089010e210c438886b1076215443082a711224544447823f10cb42ac856486190d6218485590b090c320ec06580c7017a022400c808724f622244308e810266056c4438d7f0a9201da430c15902be3a9c6b4855f00ee3aac2a4859690ab0224043808510aa454444882a71cf2391c0ac8ece90ab21ac161801900520214132888f047e391476681591ced210e1df8019076a0b0c94280890106021c01480851c0a0a9c42a8e491da237ac6fa815910ca210c8a8826510c208fc6fb4855877e0ed40be927b11b205f400c8e05054e0b0c0448083010e00a44cf885522a2047c132899d047e39440cc8dd29da30b1c16481a11da20a447664e49810602146e782c7059239241488e449c4f0b241628e269e53206c3b890ac9bf7020c04282c9058a37ea708ce11058e3ca279cc5a70b8d39561538e05810e4a347028199033a3952702d28d0106021c6eb81971c09267e4cf889093670224043890d13363ce44d94f658d16403a79cc2a7094a3d9475383731e714a660448085137e15b494c529b8b4e0a9c252861c9dbb020c04380851bee3b6c1638edca53315a44d052978d961b02943c3d7250d4a563738654a52718bc7f552918c660bb2947c2a7079e18643c3c7ef0f0d4a360418087010a37e476781a11c8d46de26891b68dd70de437586a4933f05f44cf528b8112021c31252898b4e18242e3528784a20bba942c0c7004e05542a6814ca5031a1494052838f061dea940c37924ff1a9c375c6eb104949f611086d2a4f702240428568a4f31a141a483e1203549de04180850365380e0d081971c0549d68258138846308c4119867ca4e701fc17a870ea1cf1344219846121ce12aa938c1010a2d49be029821d0da549b626a84330bca1182935c10f0f3d49a62b284baa4cf020426987daa4cb0c0c0e6907aa4c703cc16b905aa4c3076c0c6525f81fa075406b525d81fa075c06b525b86120b5492cc2250571495e0ea9230a4ab104c1fd525388063ef63c787910ee220747de5251808601da927c60d0c123302926c6030c0e17fc65d524b8c1249262e68fc39f861a92923c5a70b9549167db829ca4871a1435152418cae48fe3738820a47b474c7df51a9a352116a91dc4b30c5146ce07f80f11bc53b167618ec50bb63a6a1bec4cb08fe46cc22f437586ea19b41be52398a6e1af291bc615210d48d601a84bf012142ce163808f216642e2919c1c3021e05fa918c30d07f548be87186fea17b42f4047522d810e0c4406b522b81ca018a914c107021e373a913c1172025489623d85128f3f01443cf5223809600c2910c0f702de01da90fc5b9243b1a7433e475785ea0c843ab90b8a4370bd410f82c5055d486626c85d908b9485e0ec811302a948562738476a3ff138c8ff5067837a419c09e5213869648461ec8366a41f076c18883faa41b0b84905c0f320b548268028790a40f16942e35205876e0d9a901c6cf0d69480631586b4a3ff10f423951fd8b8a1f843f951fb8d9a1ad28fcc6310cd147de1de836ca3eb1ddc1ac51f384be0daa8f8c3b706d947be34f8546a3db1a7c1cd51eb8da20cec33051e987a2479e12c836ca3cb0f4435a51e386960da28f0c3d106cd) (ReplayFast.packedGroup 6 0x369c02c8eb300b63cfc27a84ff09fa03340ad8037020e36e437786f10dee1c6c37e90430eda467c7be87f71c5a0284428817522423b6a428c97b00ae01744c28da700b23acc0ad88508143017402d8f3f017e005c7b882f701411fde02b805d1b4e00dc066802301221fdc0ca81a105863c1c7fe8edb1ebe0b1c7b84db980ae01746d3803700b23acc0ad8062930b25ec27784f509fe033c066805d00b236e481392c102ae382471f8ec1006e165c4c2855b0022042473d85611ff63af2704c97b1b72120c02e8e091ce53fee25390e30f653b5605f916c9c13041c4c24d5783423fea4c2cdb9006e409c23d813509fa13d44bd92c102ae120c6ab8025002e261422686c92579355e026898b12ce20cc3548683103620643b890070a5e147c6ab819507b60f6409388a7124a233c38990ad04721b4a6ffcdff1daa06747044dff8342065c6ff52c1a04e4afe23d81350ab14af635a86311309409e8138db9090625ec02e8059257a056c76152bd92f636e4241805d1ce54aee0ad8e58a573169c95bce270d51409e2a688509b7313f427a897b00ae01746dc883300b6364402c8d6f09de13fc06780cd009a009495b815702e2357c6c18107037a4aec29185970ab64ae482f90c30e220dc43d887ed1b7a191432386130b56409c28f84a7096a36d295cc05b00ba015c95c8d90a577015c02e80591ade06f4083805b1b221e7c95cc3051b794ade02e897b00ae016c6c880591ade13bc27f847b026a033405f85590a46167c6c18211042e103c6d881c906e60c0c40b8d77034e35446af807b020e424295ac21d203525ee27a897aa563009400b8631089925ee02b847d00b611fc6ca928b1b9617944bd528b8d2a4a2a948c0cf004a20d2946c433094d49ae0e1926a9aeb0f8c1e448bb917623cc11f89c49aaf15d443f4d498b4a17126a3cd471ab235140cc8d569a8f351c6a4819d1ae9351e0d081971a8d456e11f85cca29b033405f8157042e395a7fdc091229a049a41ac62b096920be3cf88350a9a20ba09ac54b02693a3602e80571b4e11f46d648fb80ba015c6b1847d1abd04d68ad88fb1ff604d236ac3b323e904d694888fb019a4aac05f915b02ae085c09a928d01ce017402d80591d163a1c73f84cb0bba1b548da8e8d04dd46d6009800523693a361828e8ca52323ec06692ab017e456c0ab821700b2015c948928d1ac94a4647d915b1ff73fec099855112b13fee47d868d1ff60ecc2a888fea51b154494848fb819a4aac05f915b02ae085c09a868d1ff64ac494b928d256604cc1d988faa567017402c80571ae611f46b752b180ba0164241847f1d860574788529780ba015c6c3847d1b05456e8fa83c3026a4ac4346847b2556033405f8859042e4a2c2a5915b00ba167c94b84831e214ac68fa83c30aa22132957c85910a313d44284e5780b2015c72b51b9a3720242367c6351fd50ebe34983af0d9d372623f847d1b914ab631a86b4a5571a346bf52a990b213f4433426ba19e1bbc13587daa2830d148a052a7920e481a72bce3d1cae357402c8057254b05646b64e5780b238f402b8d809c7b395c0ae815f1c79395e72b815b1d094a8e13a8721027d4a866b881591ac14a7e31684b4a53b033405f821707aa084294cc0cf017e144a944c05d1f0d04d62aa8135129f21644a4c57310a104d694c813523ea0ecc3468d7f11f625240fc868d00ba016402b854b0aa226444ad81331ade115494589aa92931a348fa8d7f07664a6447d8135253a253c02e805900ae152c2a88949128604cc944529d8d1a4a2a47dc90903f223ea94cc135019a155405f868d23ea35fc10b83b300ba016c02b8d7d1b0e360c2ee92992516245294cc68d0aaa033405f8d7f042e04d402b929700ba360c6c3805b1afa177402c8d65026617e42a58994a52f015c02e8d831b0e016c6be85dd0bf2218a859d26f21661f6a948c95b109a07e44a14e4182ba057c72041358aaa02fc34691f51afe0ecc067854b0aa2144c09a528d932207e44a4528b80ba016c2fc4135819a02fc10b8059251604d44ad884d128623fc4ac81f902663a22945c05d00b601647d18ec91e2a05742fc915a826b033405f821700ba01642408ebf1e1e038c0ae8859109621144298e7103e604d486f50a3a146018a944c4551add47f6855885ea3eb1a347fd515b90c6213422a8852a24b016c02c834b0739431602c80571d6a36a40ae8f08a1670f9c1bb50ab80ba016c854c5af0bed409e34387c9204d423e02d805907e20e5a824c6f50f4211fc22d800700c9406e17b8810a01f1b541374f5d8386071480d4f57a02e100a7a9c11703613cd629e816b029d3c9e10e8f21860a09ba78ec505224a1efa020c04101de01da78dc5b70c513b9e36486bc9dc716dc2f84edd887212ca76dc0fd08260852768c109033a0602767c6990d7d3b3617d80df20f51cce1e382c70e6605fc001800f1d991cce39990570eba1c041568005011d3b3617a90b29d57070c087813e9d0301440e5870e9cf3110433e466785fa09d2331c6630d5e199a73bc1c9027d392e0e1810f032e05648624e4983f2391e8e986a89c8b01640a7802701ad389e40d8e258fbe171270ec6950d79386e34086a29c2f1a7c33e4e118b4e1712707c3a7242537ee34c83f1252d37de2b191ff0a8d37d630685c49bd707549164d7f8782))) (q (q (ReplayFast.packedGroup 6 0x4aca1cfc05908fe12044bd8ec881430e7c23d80a11d1a121c47d80cf017e015c4a4841f02b6354c09a8d511aee144c6c24d7788f6016c02b92991b2617744e4860f138e4ac47164d5188f6009400b8d510899354e02b8f70883f04d40508949073e11ec02e805910b215647fd88230fb216842bd841e9293354c47d8159014225226a9c8fb02b2028442c4d518d2a42aa1cfc0a111f60e7c0ac8d9b10b11cee01d873a873f121c23e847f08f60284746839f252e02fc02b8025002e4a74417844d0d6a18d482d8d54901f1d2c13644538e9609ba1cfc487014223ec746803b08a611ec0128017101e36e494e882f083a1ad4957844d01c211f423f805b00ae01342e98d951b82368c6c684bf073d203e23f929688a711ec22984871d1a028423f880f0d6a4a5c417c4211b71203e23f929d252d114e0678025002e4a7c226439f843a0bdc04984530dfe04bc1cf40a18a9a0282134c6e50d51028624388fb1d1a35dc050826902e24a5c47d84871d1a35dc05082691b36264422a916c84d311ec0128017089a05c40ab810700b6015c026882f00f600ec4bd8dbf1b2636142688433037a068406e81271b3e1c4c38d86d304d2203a417c47b253220ba4b6c55b0b2d20be0b88157020e016c02b8dbf1b2636146a984d1086606f44b68da1105e04ec392878908c217746e2482f82e2015c6c281bd00b6364c0ab80170a4614ac6e1882f1b66498c8c38d9c92db06f402b8dbf09a2020402d8d9302ae041c02680e905ee439482f85230a560dcc6e18db3105f033c06680bf002e165c35c856920b6354495640a19aee3a340b8815711f6041c243847b019e02fc02d8057004a005c94c84b30a9a02846c98d85037a25b46d0912105ee03a46a9905b013e0f6c0d885611b86135c295882e92db005c23d8025089a033c25a85b10c5a437c74640a1890e46144b689670a5602828c2c05d00b613d44c8845522c317d44d551218076156c0838d85037a068409387130e361cac7ce81811b8615846bc50e5837a03a43cf507386de483a6cfc1070fb645826bbc97b090e23ec01b8e8d02e2055c83980e31b3e018c01b81071aed367e23f84811c6e038c01b80630342367a839c47f09023c5280ec8d508aa23a2746d01d00ae25ec7468da8a03b121c240847f08f6033c05f85131f253e760e58d578a5604ea243c48700ba355c23d80cf017e3e2424185131f091c5608387150e393e6e80e86a89aef1bc482180bf002e448404f4d5788f623ec2438d57253235da7bcc1cb02713d3620783fa9aef41cc6bb815b1e9a103c6dc4f4d9aee017402d8f9b1e9a3e8c7bc8f9d05ee039c8724f9b80ba016c2418f4b1eee3e6c17b80e521c935de02e80591aed445618d8404a1bf0a442ea5073883a36e26abc48700ba355c788805d08f6033c05f84830a263c3a71ac1c91c7d35de75f84831d85355e71a8d9b090e120c6bb88fb01c600dc6ab902780ba01647614ed5837a42fa71acd7712f6121c47d805900ba3afc083815f01c6437a6cfc10702be44526bbc97b11f6033402e8021032a065c6bb818d1de535de47d8195090e120c0d0805d1daa38d26abc1bd25b51bb634186ed0a5d3546066802103560632243c05700ba01646b788fb1b4e121c6bb8d83037a041c0ac813b20ca1cf423d92991b6e03ac6cd81ff032a06846ab8d509b3716740504d5781d6015c02e80591ade06f4083815902761c8c3b68fe500b6364405f804d002e02746ab8d9b204e0b5c27e84f11b3e20dc17b870c9aaf03ac02b805d00b235bc0de810702b204ec832873d00b63644066802100fe0bf43cf84ef1aae07fa813c0bf002e0274161805b00ba015c6c882d71b3e0bdc07483229b6306846d84db580fe088436b4db181ba02426bbc05d00ae01646b7810708f6409c6dc805700ba01646b7840f1b62072402d8d91083a367c17b837320e603b46da9091102e01ec6bb81a71aa136d60b8805700ba13bc26484f11b6a26d49488e2ca0e705c406680bf04213b6e38b872e9aaf065c839473b83421cea296c03b01ba355a243c97b00ae01746d392bf0786015c02e8db71b4e4afc02c8d6f02e2360c76d859d0a5a121c4dd4edb826a02844dd8683090f46143518edb090d4afe29192bea5b7057484a8062a5b31bbc03140938596024a96bc8210d51475e2c187d50e4938261b7906091f711ec06780bf23ae382402b847b11f54b5612c83c4883f1a5c2a34417883e105a370c6e10a11475e02e897b1ce2017402b91d71abd4b4e10e826ca5a3069c04f52cf854e3ee2966cedb09094b2e33c8546a593039417b87db0f3e1bbc0018062a58f088440852c590ee173283ec2fd20f943960e490e4a0e706346bb47698e821da2229c2f7043a0b2c839809308a61bfc3a6826ea5871a148449010a58318bc25a52bda16224a28fec81b0ee240428ebc4831ce54616303916da51626aa704c47f1c11438e2b08edca0b31a8c39b881891f74a6447d8d60a04f4a646db4ffb90d21a9c81886a90cfe218c30691fc9ee34a646e24f078b5e175276dc7ad104539ee03e90589cd71ec43a54e3f8606439244ac575112938b66dc929d23ad382624085131ce917e63b8835c8beb17e433b85f49b73033405f9184930b05c494e497b88f64a62428c00d08c11fde32d82a0814301744bd89851cd6261402e897b00ae) (ReplayFast.packedGroup 6 0x32429fcc3c323e94fde0fc89eea7eb1f943d68488a7e7436422653f1877a47d29f7c43f08f14fb631b86b4a7d7332c0998bcca7d3144c07f81aea7cf13f480747938dce1e4a9f2c0d30a254f8e2d79192a7c31b2c8a185970d854f7e1dd9210a7bb443c9edc04903694f661e186aca7af0c6c32b53d582e206c2401c78b10054f4e27284b4a7a3183c7dd537d82ee4df29e7c2790bed4f363188f06a79707e420253c982ee06ba887c1b1221e06d29e3c045053948762d7921ca78b0c6c37253c3868a1a141bb53c188e217d29dfc14f072d4ef605093bb92aa15cc4ad53b989ca4a629dbc4f909fa2daa80ad015232e06d225bc4b7276b139466253b38b5618e430c4b518d0a1a0c5a84b838ae62e0a9d4c573170929d69d48a74a76307540d853af8c1e2dca9d6cb6f0c1e2e629d5d05b036d4ea62b9856d16f54e9e2238558a4ef02f4063821724ed4e960628596a7471a9c5d7c6850d062eba9d0c573144d4e7e0d881b501e2085a9cec3df0d814e6e2b9856d17954e6618d8400a72f1a0c3428bdaa72b1abc35f539381aa165a822c127208a07fa8c1c63123054e462b98cfea71f15cc67e538d850e1ab29c5c57319bd4e2634e827f270f16bc2f9538586860d629c1c63123f54a5641084f70c1e4a529c0cb310ade2c729bfcbe30ade2f329bec1e503614dee307900e9b371a546cd533f887212e2662c6c7267d32e666286090c1e32e2662cd3b0c1a33123e1c7c306b9456e11f86092496456c3368906a6f305342a35375a6ea4dde2b9856d19b94dd6689856f19cd2b1e9ba8575158d4dd6689857115a14dbe9b78ad0a6db4dc49b653738ae632529b8c57526df15cc55c536d99ce15dc5684a838aea2a0a9b5c23f1669345e2b9856d19b13386670856f0ada33aa670cd170ae633829b4c28d0be94d9e34e85bb0cf92b2e5658d170ae22b52565c56d0aea2b2a53acb7d0ade2e2a539ca7314ea15c45c54a738ada15d4539536597da15b45f24c5b98b631742b78c7098b715b42b98c5a953b338c2b78d0e95372a6c2b68a9ca6c71f842e553618b6a092c2ea535f8d3619f29aed35926b72af42b98ad4a6b315dc2ba8cea956b4d642b9857515692a5e54b8c5d0aee2a7254bc5730aea2a5a9accce30aee2b329abd35716fa15dc53a53578ae615d453846e58dca1a929aacfc31c214d4e295879ea6a308240db4ac78ada2b1a8ecc3450ea24762852c5a50d024292344c3450d121cda9a7c33d0cd14d361ef9028a6970cec21353498d3a0e729a3c0d1041d4d1611f90afa15e3efa853c345214d4d0e36693409aef0cec6bb50f5867a43d29a0c69310114cfe34686bca67b241c2e5533b847e4ce61a28358a6630d149985337862e0ba299ac5ff1c354cce19a9324a66308dc1ac532f85461c24178532d896a1374332532b866a19a2994c69b0be14c9e21e84e309694c9612a82e8a64702844ad50af868a42ba990c7a308b94c7e34b867ca5d30f4c97445f98bf21a9a3e1c7c30d514c763f0924693c307cc4f0531b8c12182c663520387a6480a98cc7f30fc2384298bc3e124794afe36392be92cb02844b249438142250a98ac17703654c4e18b8404a623430435347e98fd2200a987c20301ad4c3613f85f4a6171b2c35e53098d2a42a2117c22f22894c1e8049144a60b1a542fd5303846608942ea51218d02448449853018c06386a97fc60f0d454bf607f8518a5f742bc35452f9903a1aa297bc81b0d514bd62d792f38d1e17c2978cf9b080917e62fc881aa5df034410b52eda39e08bc85652eb88aa179a974c33105e147f68fe8fbea5cf074406b52e58c0e348a833c05120cd4b8e3c18fb8a5c3028446652df84aa175243ec0a110f94b76115830f05814b6e24885f4a57f1a3436052b383a20852953c3df085549962fe92a69e3b039c78e473385f21cca91cc53b247146760f0919ca0a30714828470380a61c0a243c5ff090d1cee06e873aa093039c8244ecd80f63b328d7c05324c90df6073837ca34b072c8d7519589b246928c3c1c9230d1c7e181871e812703f48ca403d807a024a6dac0531b69493e2ff924ea4bf0c3492f50e182be4382156c2ff055920ae075882a905303a4414482789a2209a40fc1cd103d20561808814902701544094db1807636c26b4c62f1ad148161e89204a40f17f490351d18c6247428f4c3b523d146163659184a3bb18b48ee52b186220b6212fc3d704bd4abe3648e1c8e531b1c3944fc7861e3f1a94fc88b253b15dc4b75299887212d294bd1b5125d49360b48fe8a457179471651b580fa01fc8e751938be2463e2738537237d2346468857311bd46161f88ecea2871a5c8b2511981e24462890d1cb0d4d42f633d85f6a0db16c431685d4a0b3057471f500f8cb248fc3544ffb81ca38b27b8d04b00c93c8620791929d1b0b148364e2da36a403a333c2210ccd389e2c585649b671a7c34e84749a73182c302860f1a71368e34f85430739330e2fe860b0c12330a65bccbd249a32da6a9c0351aa5368624e80409b3f0874181826c9b3719f486c8d938b7600c26c6c437228535de36886648faf08ac3eb4d5381b642f40314d51a31e0fea4bdc1132139252601b922a91f7088c14144878d02169471386a4883f16942ff9058873f179479040a180b2015c050848708f6033c05f839f083e144c6b8441f8142)) (q (ReplayFast.packedGroup 6 0x3a8271cc05b00b217642f28e9e9377017402d80591d8926d602c85e50bba3b2a4c5c4f9131526be4d786951392273c2e480cf017e017402d898b0a2e13e47c28f430bca3e524d7c05b00ae0cec15049a586620a624c8c0cd00421ad41ea818c92b715cc4c54909814215249dd48dd8ae6233a2e4c0a112b617242a489909163162c2a345c980ba016c2e4916090b348fc352483780ba016c417cf3f0f8714ac7a245c98b921f0c41789088f87539c4dd80a112b620dc4da89af29ce26ec1d8885907560e9446e80a112b602fc06682170b92016c02b8db90f8608dc14e83351162111c11f89a4936b26bca7389bb076221647e0881b0ee20eac1d288dd017e033410b85c900ae26d430192bd1b73056c0ac8d86935f016c02b829f046e539c4dd89af214a26924d7c447264526ae1a3873692530d2c34c839c905f04cc41788588b9345b4a7389bb0b9202844ad88378bfe42aa417c0a10aa6256a2e4c0a112b6154c4d785c9069224a22e4cdb91356409c22b882f0bc6539c42c89bb0d061a8c41186e910361f7c050895b00b21d442908e970b92125c76445c98142256c41b8e391d3a1724855c44713493a7601c926f23313a5e02c80571ae538e607380eb02c536e6a7389bb0d061a8c40d87df0d2a016c02e90ab0bee26946b3c5a30b8926bea7389bb0d06017402d89091ace26ac34e94a5215616dc4d29355135d359ea7389bb0142256c223848713492616a6a881a905f016c02c8e99105e539c4dd868307620eec484927f11b920be02c805700b6359ca738523002e008c42c85591d3238e40af8e7f105e36e44c283b5083a1ad474b8497088e3a7c14e8e9d04ca194c31989b49c73016c02c8e38a4ff0d1493f837aa9cf02842a8895aa9cb1b2476754e386920f841bb54e18c661b4419b8660a9bf1a74a52867b0741537611882c0a4d7056493554db8c56188aa6cc3d906d9476e1e891da807b037c01e549f8c6a527a135c05304d5221e0408886a0bf014482f4f5d83763d7205dc05101754f8e34793e2a0eb179483a839ea4d706f4a3e51a98e9e1bd4031800504dd41260ae904908fe3f944008011000646a2810c07d24d5010e0219020a9af16e423854d58fbe1732a69c7110fda1922a68c6950d7d533e31894cda63223aaa65c3d70d6953261a78366a98f18c42ea51d3a3a61a92a62c11f2059530e1fa83f301ad53063118fc70bf552fe0a4839ca97b0e6c14383a0a97732ac2b68cb4a88b021404180bd018e5112a5cc141073952de33c8118a96b0cb433154b38d3a09fc2f954b1a44206da399c0df0e6535ae0af81591ad552be14583a0a95b19ec33b839aa95709dc11a54a98e5a1bc2a53c5630ad216240ee80d6a94b1a742fb54a3a5c2259405090af11fd528607d82a0a8cb112ca32549f8b6a09342ea5303a6060b02977c0c325dd52760e89012a9370d4c8095479a4f651c401852a58a26198a194c2ef05e20ca4160426384c651e271ec3d9036d36061a5921e859b0a9c1664d5d9c7a36049528d5ca9330b1420053c983ca4f2260ccc19185a15bc60d4c198ada15cc60c54978ae62bdaa4ad0ad058a4512a49c6b1036d51fe044947ea9231ac4330548fa8c2385aa1fc1890ac94f06a1f93c0a91b0c24311548b86120ae2a44c2a707914f9606093e4a90f07640a75485844a0afaa41c1d902260532a40c1db202551fe21c8030a8fb041c09d547b86220b023b9c77306b10fbe17f83eea8f30f64a3643ef878e0fbaa3bc4e708e506160c281b103a60462a3ac52b24d542868508396a8e30624a389473a7a615a2a38c5630aca12d40c48fe2a8df061c2b2546da8ce0d9aa35c69d28c219f2a34c03700c93e9e21b94669b933e9c6e48faa9b4f11f42418da6a8cf0d341a78030a8cb0f64222945ca8c30d44a305463870619f2a30c3530061517e2708512a593014c9645449a8924e7aa2ec99f06d60d34018545b834e044c0ba54598d3e515e1a9867c840706dc0da820320254e163b89384828f1a7c0a34faf89ee3ebaa2ac3550cf9514e0a591eea8a31a4ca25544f818a034c10b544d82e206daa25c35307314c3e103930ea893075c0d85447868e0d145d25445842e06baa21cb8509ea2dd2a20c7df1c2150fe34d85f2a58b4b141ac543d961615bc587543b992a15bc65454398b4e37d2a1bd217036150d607a9196a86710dc23a54318542494414d4d418c0235028edc3b523b550be3429354a85b08fca15d2fb0ce2507a975c63925d51d963b282d2a85308fc48354278ae62dfaa00c56d28010fbe08483eea84b15246514d938b72364a9e7c5bb279d508e2528b7ca8434d9c018541fa5ae171a9a5c6d12695241e4839246a83b0c6c7dd859f0809506e3f0900506b219c42e5511f847e0d1488f4e8583f204cc74254198d2e1562a0bc24904ae00c2a0ac69d04fe16e423285f6a8270c4c2fa5411877e476aa07c60927894c6636492af0cc2457432f52d78fc64b5a79cd3191e71476634291d8a81b0cf42878662a8170ea41b354098e1a1f342c154078aa22dba88fc68b223e4ce2a02c1770361500e3d687e492270f0448954018ae62c6a9ffc31b279548263c791149e73169c30c47658eca1f9a43bd33910ee3ce2877d0ef0cb11e4e18d8fbb0f2610021add01f24120d6a393c7710e4d4ff62728596a7f715cc6774c918ae6) (q (ReplayFast.packedGroup 6 0x154c4f48b1d03f2152458c813324f22bca4a9c259279a2c943e5c60f12a50ea63e58b2707521a4c35686b120491f2e3e5895992b22c823e5c3a50696229c455869d04fe0e641ce8969163e18243068b25161650544b08257282e256c3e5496984b216bc1b286b30ba9259e2dc846d0bed25861b2895b8d664c624acc5ff0c0e2c7c4a9c4471615253e12c83688a4f16bc58f8609164a16dc4a292af02ee16bc58f860d1616182459281dd114e22ac475858f07be503406b83f715e62ba41a485271f7d25162b2856908824f4a4a1c6970d7a162c49dc4e50965245e27b8655122e171249ac34b281524ce2db85f2925b4b3435149258962158a1d7c91307820ebc7db829a92470e8c812491981da133481b4903809651fa47ac58b0ac523ce11b82f091db0bdc7fd48e983a2021407f906891c7106c10748dd83a2063246bc0ed21e5235602790da919f2eec2b68bbc918b00dc084819701c60604a5480648253410c09448bf81f6015c0f190fa90ff021c18780d690671344219845a9063122c8a44415821206ec0c04233857a0ae411986208817105420586b49007072c89a449d893a03eca2f466f82be057471d45e78c5e16c496f45998b62188a1d6c3ad211d149643f878e86e3016402b837083cf200c2f340258b3204d4292836f03ce21044348fc110361dc401283c5267208dc02d8057053d00960f388691f82206c3ef88410ab21494012805d00b6111c337885f0b4616942fb88628cdf111c42f85c5268a182441e94e110cd079e2ac85250d160094099883103ce23cc7e0881b10321f7c3bc9007117e15ec7ff866f088e238c41985c4917f1b2c36083df118a0d241bc48bb81ca019a419c609137623b20f3c52510621564012834503ce111c4e288bb10664cf245dc05d00b6168c2d285f7139120ce02d8057046e22ec0fbc3310539079e292834510621b2c09985590d16028401285c91f824a0440c882307be1de480386e90fb21b041bd857b06063ffc29a85210a3e125c0f381630b42039c2b990af10663a720f3c0a100b2015c0f381f7205a057c6b88d7309961774990483186de20c2292c0cd017e04d445f8217129e233c4a781350b9222fc01281cf11ba016c02c805712b607e47e086831036209498887710f2e0c5c80f83df07420d0c2928358917f22fc1d5908e917f22fc2e4486f8bba3a2a425d2bb1b050f8e1f184008bc30f5444d45998bc21722026c5750b91009602680250d1a265c2a48964804b009402685990b92033405f80590d1a1a6448e884b10d2085c1e28e8490971a34026855312c916663468952809b0094026859910961a8434c8831878a45322ccc02511aa01362e4804d0b3617242b985990d32240a2ccc04d0b92166433f86a7104a1e5c20180a106de0f8449186a1004a033405f8553042e0f1424b8f088a4b08dc14e404d8d3201320e7c5731289013634a85c90cfe1a9c41188d70aea21bc40c90070ef2206c3b880a10a4a055c47492e111fe25844188345267240b429781cf009a20943cb88230fb207ec2d080ed0809073e0f4813707d23d740e7452f820e1484298404d807e028402e805b00ae013409387130e321bd403288f50a5e364428f926e91eb116422b90b291d3154c29248d78a4a009446ac553128521be292869710dd149635080250a4a1a641e2914d0d2e214a292c6990cfe1a8401286a710321de41e280bf019a085c02e869511aa21044258863108a149435d884707c2538c7c185e51ef9235635088cf878a395a466c4d9043a41d2292c05d00b6016402b8eb71f0e3d146d58f0b0a52057443185251089226e368920090ff1e0c2f14371841205d2012c89b0b9226bc1b88909019a033c2cb80250aea15cc43f48bf8ae6240a012c3d50d961ad433f86950d4e206c012856902ee22fc2b98924917f1e0c33b91cf054a15cc31488bf12fe0a9c45348bf8d4219fc31a863312fe25d47f89354804b0f5406780bf004a005c2b081b52582416a44dc67f135e17241b886950d321a9c40d87830d9622fc2b185651322127c94881770d860f7c2f1893311ea24ec89089350c5e18b444d9345125922fe2b6857312d121be050855312b120de1a294c48bc70d1c1e545e18ae6259a293d009079514962f191d88a2f246427c890286eb15d443743718b92242406780bf00ba016446a86cb119a15ec2be88d706e2149c29285630aca264494888ed119e145c27c8ebe86e3242446a88cd135e15ec365867f0d4e20643bc83710bc21a6445f837507be1b0a2f0d0070cfe14cc34a89b511d10dc633f869511d21a6445f86a7103215ec02e852b0266210441b8371077e1cdc2f08f8a906f04cc42083bf106d233634c88bf135e242446a805d00b6016471c88cd1d3604cc420855325c1233648489af1c721a6445f88d50cfe1a9c40c8779119a19cc294837a919b242434a901d119a242446a867f135e1a6445f86a71032401c7ff8553108138e634c88bf0d2a23a446a867f00b238e42f285e30bba1a8c40c8ecb0a520dc439b4e398d3222fc34a88e900ba016c02c8e390d763b1402e813306e621041df8f7c9c73017402c8ec1251204cc1df88409317262c4e749af8d1a26ba4ddc0570676016c14e8017004647aca70863104c926be4848997135e0eac48e83bf10d204cc02d80590d2a27244dd8e39136a) (ReplayFast.packedGroup 6 0x1a1415286a510361e0c7dc8a04a5ab49fc52685b710ba188c1528f7b149221ac52786090d2a4b544ff9243068a206c3c18a0507923ee41ef916514214b5693f8a4d259b09fc960c5b723314af636583d307e247228f2ca110d96479293fcf7b149221ac52791f78c124ae215dc2310575366e473840090bb1acc4358a4f1ef6292434a885d0b9247dc528860924fe110c22492bd13ee519c33e8d9b0b46267c11b941ea57b1124221860910ba172495e94610cfa15242d18a370b8a1a0c7e152bd8c1227fc342915b26aa27b43178a4ca4ff47dc528927f13ee21ac5278f7b1492182495e823f13da18bc95c8a4ca57b3dec524886b149e1824a15527f9ef629244358a4f23ee2944304927f046e012c2e6844d0fc636044109242a4ff1acc515886b149e287427b91f714a23dec524886b149e182434a836b0cf60d2c4ff8685125a113c2f851f794561acc4358a4f1ef629242a88a1d0a22182c27b927f0092011402592bd23ee27da95ecf7b14923ccc11f8e371b8a15dc6a9527f9ef61544226843708761a542f8513b803a44ea91fc0e5219d21ae93f8a51247e16dc52685bb0b7223ac95781e31ef6292442e85c9299a18cc51593d313da21ac13f83f70bea0aec50284e7054e035ca06833d143a198c30680f51c4613047b6486b8b922174a66863313da49fc528923f0b6e293447592af03c63dec52489ff0d0a21ac9aa860d143a4aee1fd94b506264b6a435c3df10ba17241f9833b140a198c153834923620f248ed878513ee4014435527fa47e16dc5268f7b149221742e491f5299a18cc4f69343077a27fc74e89f6a47f23ac95781e30d2a48fc52891f50be60e14189891307f548fe7bd8a49247e18ac526927f143a183495c527f91d64abc0f1869510ba17242f885f308ce0c4ca0680d6a47f172442e94cc9ef7111c2e4885d299e293c50e8f7b0c1e48ac5284f7b8b5e49bc4f68a2b0b922174a678a4f143a13dc288923f0d2a3dec93f8a510d8e47d4489828b142217dc3c9918f273949fe91f8a2b0b922174a678a4f143a13dc2d78659100e20743518685296627fa91fd23f0b922174a678a4f0b5e49fc50886951afe294430792baa47f48fc95dc44714394a461ea92898ba61ad2921d24313fd49fe18d89ed24df095431a85d4a47f172442e94cf08f614445158a4f09ee16bc34a867d068648ac52886950b5e17cc1338f93070227fc34286a510321de41bb83df0d7e1abc36592d51e0d48ae9f18cc4a3d713dc32c51d98d2e1654360407585360a7403a83c4a3331a542f9517d8c0a4baa3b4c04f0ed145b607280e901da36123b4c05100aa35ba121c0e505ea087c01c82c506421da41214fff9ffe433a87dccc522ba1ca2822c107037a4112769c5b729b537f687d8ed31bf945862bb803ca26b0e948be50fb834237f2879c30304e5438e17b90db8bba26ea776c07f00fa3bb2869c69b279e259c01850b789b248aa859c0db00cd396626f84769c9b3ee41f0878c8f8f1df43e383790a6719cc2994e079bbe39640cc8e4c9bfb381c0cb8dfc9da706747694ed98342067476c485990b21962855c035011d29962b78a64a14f043c09d50758b6218b483a5077821e060283ad48d21f941a611882b8a05b139487150279cea11fc739501d82ba390a80cc2311ff93ffe86983209ff71774716448b891636327fac43309a211727c3c03500c92ee6342868317713e0e26e92989efb063474dc01b1d353c2e016801b0c5a1132762c349079535ae0ee818c9ab707840a9466f8cde35ac6ad4ec19cae20e275bc04b006211144ac4ea180fe01f46fc4757843e0b143ab445385fa114a74ec34528513a6e016844c9d2f1134742c02f005a0d5486c4a7d94fa15bc53c4e3b837a42dc09c4e3982b2376a54fc07f05ea0b1481b49df959e277c0fc8a9e9b6b4e7c0e981b09b57044ca434a9981ee085a506c15302a2030400d807693b7138c21e847893771e8c22e89b5801a26be0098810932326440fc81f313b5264650681ef153125fe2b493b90ac9258631891ea8b3318b42cc48ab89b61922453c05100a60dea229cdb508a51f2e35782e88a4f419436c851f28f90ea60ef815286cb0ea45938365164a18243e58b1e86cb0ea4593896116321a0c1b28adf0a4e2c2c3068607163e2c842d793cd046e429ca598ae88a4f0ea45938527164217fc2238b1e8a4f1a54293867b091a17c2293c8a715d20ea459388ab0a4e2c6a455c961163214741d48b2706ca2b7c33e85a323b1229e45388ab04fe4abc475940d0bea078c1fb897e8a4f149c33e497f88ce035a4bac20907aa50424b0c54907522c9c585860f164a183458f88ab114e181ca678b2092b708dc8574959809609921d4c3a9163a47d44ac83b315d125662aa89e923ea0d9456f868b02660f04580895907c22bca4acc3452032407a1d4c54b16310d961d48b2706ca2c7c4ad86cd164a182c4ac495b87522c9c1b28b1f077a1ab43478b210c0225662a88b0a86cb0ef412c895906ca1acc35890770ba9256633c867b0d5a1abc2ea43a9875225624a9c3bb129d0ea61d48ae9114e22ac4a98b1f0c1218345928b0b12b608dc47593190c562c7c5918fbf10361f7c923449389260a824adc8a71156256c58083d11fea0cec8ed83b5269619e433d829b0546075413e807301ae119c2f8495b95d2))))) (q (q (q (ReplayFast.packedGroup 6 0x133c6f45223a1b2488aa9bc05b219e018c6e980330446436401855359bb60e246e647a582d61e92a99c1e1029d54c623e8de6aa5f17746f3552d807246daa95c1551b9954a620e8ddaaa4f039c03355259bb2548e14b8ddaaa4303b4329850aaa3f1774137551d91ae379aa8dc47f2a3308646a25517858a0c8aa8ac3891bb5544e2ec84330c2a209c87387b30a5641e46e6921909023514a88c16b093105160a2839aaa1f0e146ed52c780fe4b1aa86cdd7241e373a8cad5072329542e009839eaa1305cc6ed550781da0c1423f90b6aa0b086c110947b1bad3fbe32785db05ee37e403f800b1bae3fbc137831105861d4c15e87ed0c26190a6fcc2f700a6204481a821b04420b0c7fe8dd691e3176c4788df8aa07138c02e864f0bb60bdc9168dd720fa1d4c3f686430c264c9a8cacd4512f70a546ed41678c9e176c05b81b905ee378c46b8ddf00ba138c21e8fd312f637740b3922d1bae41f43a987ed0c86184c25a497b839a07146f285611b9d059e6f188d71bbe10f4271805d062e06e446c826712f6373c0dd81c3038e37446e68de50a86276c0b3814f02a6006ca3585b71289059e07b8167054125ee2b08de5039607046e68dd10226498406188d9261e25ec6ed48f18002002c47848d78bb211f432880ed0996465422e907911ad465632880ed08fa132c8ca88d78f7e235a8cac013000e194417d80ed2a060c8c16185d908fa132c379874d00ce09bc6a28dd50512374c1628dd70fae184c8ca87af0f7a235aa81c5d905f6194426587670f5e191aa7fcdd905f603b423f90b71baa53fca80c2871bb553fe6ec847f0ca2132c0768dd30072019c37c87c111af235c2b9850aa9fb077c898d13129f705b46ed54f7837253dc6e8911302ce044c6e781c51bba103c79094f981860feaa7bc1bb1b9e05b4a4154f5873e377aa79c8d90c9a193c6f18dd9061a202a8efd1df0bc553c61ed8099036d53b636480d71dce13843325287867a19a407d82a29bfb416c0d748659bfa21928c0c53b0cf9424e2b28fd29d2323ec1514df181c6424a6f6cded05920b146f84ded9bda0b1c7485009a8c247b271ec6c923b1381603f94ec8e8b1c643a24df9860a1c1a53dc1c31fca415c39f813b23020602008c01108b526765e4857714f51bee50c8573143907f608786ff0df61c04832872b0e7e41540fe817e92e3092c836486b915e04d443549518a4a1002450c27f054121ee43d88a092970e9c8f14947854e22e618d8e4c9127020c04281af112622e470249399f7e40247dc487b90f625444a58947124205f6153817c91a7020c043928682fb02240418087010a02347108df9094a05f449c4883810649ec46188d31c7a220a4b5c9790ade267246cd27b11b225c42b6896a91b315bc2b9899a91a723642b788d2a9df0f6443050dd8106021c86e54ed85fe417a730c2c9058e398278dc3350cc1246e317891a9cd302240438f1a9c0f19e433d85f09bff0a9c7264dbd82b639a2444c0cb018e49ec2a5859682f71344444417982f205ec8274d8b8bba36f26a7c17300ed35366ff8e069a9735346c58d4b058a353a6c5c2c70592362a8e4c0c9018e210c1fd4d998cf242f26c4c19903fd272e1e991c8927f09fc2fb867b073120ee1d5883a917322e44e582a7127d35366a68d8905963662a75c6951dc553a6017802d06a9539e12894d8a3f718cc8fd54d587aa460aa66c3d1133d5316306868326a952ce2b48d6b0ac52a2ea598c2d0aea2a2aa59c5710ada2a3254dca9b0aea15c463854a98ae615dc5465151810e02248a854a585de03cc04f548d87ae094417449178c16245aa43c58b2235502e1468174a7c703dc92853bb8c12180c529539d820e072c09d533d8ac23f6a844c68521124ce299bc67106b14c8e0cf8a4aa64301a4878d0f11065145607a84dd0a29410682085c4a60f087497bc2f704dd46e60708833097e46e2971c0fd05e14b7e11289029e3b12fc78e52438d0a474a8fbc5931dcd479634e83a0a13f0d1c15383ce9ef718bc32b486b8c561b1c32f90fb0cc121769da929890af3d1c75c83731f01195e2db8622833f4b7c52891e510d6293c7bd8a490d2a175c8fb8a4d0b6e195c4f688571422067c35883d70d7e0f141c2919890af29347bd8a4910d6293c8f292df14a221742db8623054a281430486950d960eac1da86bf13ee0f7c9839242833f47dc52685d71ef629244358a4f23ca4b7c528885d0b6e188c152865713da281430483fd033e0e9442b89ff25c61e3a0cfcf7b149221ac52792df14a218244fb92f723ee293442e85b70c460a9450283470d2a1dc43c190b1228a0f3c0cf83df02ee2774a2486c490af0e9412889ff25d61a1484f46578c12215c42d942d13ee0e941da89ff14221a1418d86a5104220943738797222a3eec32b8401037e03ac26783e729a54bae1f08fb908020a9499b51f79ef629244358a4f25be47dc52852df90d6293c7bd8a4925be182c2a88a1ca5bf244c36393410d2a4b7c52685b7198a466435f827d22c54b7e8f283bd13ee244c363934113fe3dec524869510ee08dc35f86bd03c60fec06a830d06260a742f985f50b7214dc96ac49508e147968f291f514a149fe29b8fe0a3cb1a5493f8a4d0b6e4b544fb91e513fe0d2c33e51e5a5aa27dc42e927f149a16dc3118f7b149221ac527860923ca) (ReplayFast.packedGroup 6 0x2c671d8d4512f611ec06080b102ae1d3a058c0ab1bc638ec6a282191ba2167426689bb0ed6375402981b9016237340ef81d91bba373c181807d0e1a1cfc53d8200816302ac6f184cd1c76351410c8dd112f611ec4dd871f1bbe1dac6ea80d31a9e076c6ee830306e602c42eb847723fe148c6f0808120cd353e71d8d450ed637546a782f72a49353e6e780ab1bc6133471d8d4512f611ec4dd871f1bbe034c06090210a4611c46ed801f1a9d38ee4bd80ab1bc6367e2418de692f702ac6f189bb12f613346f28d9f20b235126cfc0ab1bc625ec2648de1099a379438f8ddf092a49fa6abca7b1c7525ee4bd8d452a1225ec6a2871f1bbe1254060874e94f70ffca9240b18ed637540558de3137602c40dc8303220502c60558de313761c7c6ef876b1baa034c040807d016237846e7843d03b2076c6e68ddd04ea148c96a497b9aae37440558de313761dac6ea897b00fa00040048dcf03b2076c6e68ddd02ba3dc48cf497b9aae37440558de3137625ec3b58dd5037241643838de5060637740ef81db2ae637346e7922900d61bd40cd8a7a9aaf02ac6f189bb12f61dac6ea81b9043207440ea8d451b9e377403e83030e0d26ee07380eb22ed25ee2eb871f1bbe034c891871f0ecf12346ef471f8156378c38f8dcd03a6374407584cb03b2373c03e81b90ed6375402981df1bba0c0c0f08de50b3a1c343e680d30b0a156c2af8edd1bc11d3e02280768e3f02ac6f184cb0ed6375402981b90e9e374407587670a5637940f181dd1bba373c914830306e601f483d905f0e9a055c0ae8d4509361dac6ea80c124a21c7a3b3c0ab1bc61d3c6e880eb09961dac6ea8053037225ec6ee81db1b9e01f44dd876720f641e4a98845e8ecf1dac6ea82f71bb202ac6f1874f1ba2132c07590490ecd26ee3b5952f1ba925ee0558de30e9e374426580eb0ed63754181952f04e91d3e0558de309961dac6ea821903a2075c0ea8d451b9e37946ee80e70a56205a055c74f1bb202ac3b3d5231a891d3e0558d4509321dac0558d4512f60c5c0b9829a8e3f367c6e940ab9bce1dac6ea89bb01c637440e981d103aa37346e78ddd06e602ac3a7871f0e463f94002903f0dea1d9c2eb90f2937755c43b58dd5037255a46ef85dd090226ec1818ddd2ae6355c825806aaae707540ef8dd102ba3732478c30511e155c605690591bca135c6ef956989224f9282cc76b1baa06e40f081e303ae37346ee90591ba1559624891fe8b03120c2c0476baaba1dac055c0ab1bd11daeab6876b2a3303a40729177aa3237423b5cddb051e35146f391770dee1db4ab28ddd0ed637340e98dd107fe0c946f4556583be37343b5c76b1bd1355e0dc81df03b6078c6e692291aae3792192c2fb064945de6f3956d01a6039403584811bbe46fc6f4853d0ed637323b3c06300d2039c2408de31fa2377a3a7c1d303a2373482a8dce8b03133446a40abaade379c0dc80d3018202ac6ea83050bb61d9c6e6815d1ba207440eb81d51b9e48a46f28ddd00fa0dcc13990610e9e1d4c0738fe50fda378c40186471bbe192c2c04767860a06e40e98dd101c645dc47840ab809e017c0dc876b015655946e68ddd03b2074c6e78dd100fa038c3ed8ddb0ece55a2ab7c4d909b6133c26a8ddf1bca378c6f0849124fd45de23d84810906377c8bb8de2a8eb14ac22f476b8ed607546e8947502ba55768a58d448ed7452c6a2955d00fa373c0e88dd102ba1daaaaecd451bba0c1c0dc955d02ba376c6e8828b050e075c6ec8de71ba63794072864f0072136c74088d50fa6120424186471bbe378c2eb8fd0aabb35146ee83070ed637440e881d71b9e379426d956f0072374c142955d01ca3762ab7c1d71bca136c1838051037240cc072956daad637623b5c76b1bcd51d68a581e31bca136c0ed8dcf00fa034c6a280e3015651d23b5cde91a8a038c6ee956b1bb2193c414876b2a021bcc8678dd2aad70a2c6ed5569851637641ff83258c9e0c92aaec07d03725574865556581a607540ef81db03c637446e68dcf1bca038c0ae807d28eb51d4ab28dde8157034c06080cd1a8a02ac180830705f6375c6ee8dd91bd6077c0ed81e31ba237349148de502ba0a146e9803900c61bbc38d88011f3a559e29191bf1bbd559681095038a4646fa8aac05d11b2035c91682f306260c346eb8dd51bb20884951826f0ea61fb48aa86152a063782ab1c305098e191aab0c0e711a9557e0ef8154aabb00e4aa2555b82ae04e40de81711ba1197607e865caab30a34a8e8dd8a2970a3c6ed413da29604f2951c5db1bd1425e6f48651099e03b42eb82f301aa148c23490971b9a01440e482751baa0c3c6eb92730fa6191a13ac1c900a20dcc8ca907b21221d340078274a32b002400592a29fdb194407682f306260c446ea8dd7232a374c83e8fed2a2d425e2369096a03701fc110901aaaaf0bcc185830d1baa377411083731d5709d43908eaaaaab37a426c84db1bbe554e29b8de4aaa306f40df954f9b9a0e446ee554d82ae0574aa5c14d1b99440617a82c522023ffaa95c5230a5654aaaa4c4811bcd3f562668fd4a7df078c18892dd1f8e18bc9f78feb07f54fbe273838d072619f42f6853727dd551e8b78ddaaa8b376c1438dd2aa87184c160554192f6374aa9fc00f04dd54f602b80f901ad54ee0ca818c85ff01fc17f907aaa73)) (q (ReplayFast.packedGroup 6 0x2ac0a18ddf0bca0e7c8308013000a0dbc23090330a46055c0a941438b0e014c0898dcf00fa3aac83d86f302ce035405581430c9211ec29e91588c9323c46f34143805a055c0a1806b08f611c2321c643099e13646f188311bbd190e02995190b0e059c0898dcf00fa3aac387876d207e190c6ee86491a8a08646e888290c9e379a324c5870226373c03e8eab02ce035401680ab0c92377c2f2906106de44c2324c54308f211c42eb847b0e0d190e06a80c30622375c110839f03e2377a2c3c16701aa030c0898dcf1d56008401380a9016e071c0dd81c51bca37446ee821924be0c4c6f48d451bb237540f88ddf216e541c23d945f1bc507c605581eba2aa379a0b3c021004e02ac3ce8dd503d6035c6f485871bc219246e880ff0cba37640f881671bcd07c60138021015607ac06b86491ba246cc6f4865d1bb2194426780d903e237743ce8dd50226373c03e86431bf119262c38de11bd21e7432490f32582419a324c1131b9e06ec3218de9004e008405581eb01ae03643ce8dd500a601f4755802b0ff1190e3218ddf0b0e37842eb853d13b5190e2c38de11bd2009c01080ab03d6035c06c81f11bba1e746ea80530226373c03e8eab005a179426c87cd1ba206ec38786430fa649a430986488b0f37a40138021015607ac06b80d90f3a375402981131b9e01f4755802b09aa161c6ef85e50f9a37440dd87f98e1e4b1c3e98dd72a8619223e6c0d9043246cc3dad51b216e35122c3cde909aa02ac0f581f11bba1e746ea81151d5600b42c384790bae1a5433e85b71bce53cc32387f90e9a541413745879bd213540138021015607ac06b80d90f3a375402981131b9e01f408a8eab0a463fe46f281c70abe161c386464380fa41841b794fc83d71e746ea81eb0c86375c11084c70226373c03e8eab0f6a377c2738de51bd2071c87f88108f6b1f346f1879d1baa07ac3218dd71bd2088426381131b9e3aac00d839f0bca1d4c9638789038e1ed46f2843309ca37823e6c1eb0c86375c263879d1baa044c6e78eab09be13846ef8de91bca17940e392c683d707c46ee879d022602ac4dd8de309c213742b581eb1a8a03940718dd91ba2104c0f041eb9b9e26ec6f184dd1bc213846f2855f09be37a410c81af0bea08646e88dd51376378c26f8ddf0bca2b140f595091485190e0f88ddd0c86376c1c394f68c87131c3ce8dd500a6044c6e7807d1d56006c387907b207e41e46f4864309c613746ef8de30bca542c3dac4c7018a11743fe847b1a8a05ac03b46438226373c3ce8dd500560b046f08de9098e01f475580530e221edc83d90790e1e1f4c30991dd0f6a157c6f284e709c2377c6f185e50866190c22e84f709511ed6263802d003612ac2198ddf091a11320f8c1131b9e07143ce8dd51d5604140108027005602ac6f4881f01b226ec06b8de309be138426e8ddf1bca37842f2855f03e21fec3da88ab104e184c1608dd683e326ec6f184e11bca13746f0855f015a415c3e681810b0a06540f8924d1ba1207e6f481131b9e07143ce8dd500a601f475590bf21e61c3483d87cd20f23824291881f1bbe17944d78460903f148c0898dcf0a86379440f855b0abe3f4c6f04e098226373c03e8eab038a1e746ea805321e61c3c3e98e091bca416487fc5db1bcd416675588ab0c264162704d0f3005a45ec6ef8ddb1c1205b46ad4e098f3a37542f281131b9e01f475581c51c1143ce08a811309b6136426a8de51bbe37847fc89daa17f1a5485f50598226373c0e2879d1baa014c755802b20b142fe2eb8de90226373c0e2879d1baa014c08a8eab005619f42db90598582375c11083c720b20ac430a8de1258e419e01684c70969416603e8eab020a1d6c83f90572186060c26c84d50ab6377c7fb8de08f3b54543ce46db89b255646a2847f0db63f562ec8de68f3b045401582830f3a377c2f6c5ed0bde19f23cec02b050637a42eb81131b9e3aac2279059229635143ce9067038e379427284e11bc2378c7ea94fe8f3b136401589bb1bc613742708de11bca379c219855f09021174a89879d1bae1ec4aa184aaa0cf452c6a28de909b2175c03e9066a0b337a401080270156035c82c8d452ab203ec6f15059804e008405580d701b200ac1418de909b2175c0898dcf00fa3aac82c9067aa921b6a82cc027004202ac06b81c7037637946e891b324ba53fa824cde3236603ec6e88d4502ba12040354fd59bbe0a0c14285d726d2374c6a2952d1bcd3dc6010802701f643fa755ceab1bd20becab64eab9baa38ee1828de89aaf1af433b86208b0f1f342c34d4f85f637a253dc1cd29ee0e1c6ee497b83823f522ddc5db060a09bc3a987ed2ac5008e2dd802f005602ac0118dcd02aa11bc34d8469045a4f02011c5d7004609e46ea402392f626ec10d8029004602ac1828a7b00fe02046eb8de1061208942718dd32a7a035c6a280fd1ba209bc0ae90530dde433a53dc305099e26ec10d881092f700a401181cb037a07246f28dd11bba139c92f476b860a14ac2f28eaa8e3f05740de8105000648a4a9d90be89df133c183907a83c305a483840b1a07e199a055c1b90ed637540558de3137625ec71d8d45043237440588de503c2078c0ee8dcd1bba373c914830306e601f438f905f09de355a38fc0b11bca38ec6a2897b08f61c7c6ef80d30182055c03b801f2279) (q (ReplayFast.packedGroup 6 0x72c09e8ddf0a560144755810500421e7c38886db0f12378ca3a88130ed6378471c88e91ba11c9690786498d9638721c9c6431baa0e6c18981431b9a072c09e8ddf0a56060c6e781171d56041401588030e4a1e24324909100fe02040068dd71bc211842eb92dd0506187c1c9867c8c9304f43ce8dde8737190c6ea813d1bbe19241cd95191bb20c2c3cecde91faa26ba1cdcddd0f3a04f46ef81050286373432488030e4a1e2483286431baa072c29581831b9e045c0288eab0056424417f800d1bae118418785d705061a641cd479d8c9204f46ef81050286373440187250f12190c6ea81cb0a563aac145876b1bb2116ca8c800d212119263218dd5028637340e5813d1bbe14ac755836f2ad637646ed9519051e0a1c3b58d451ba600e403386f90c9223543c485d710a11dae1478de709023512321c79d1bb204f46ef8de90bca190c0a18dcd01561dac4d7836f1e4d190e09e8ddf028637340828309061a375c6ee83730c86200a3d1c5e505611e76a8c876b828637340e5813d1bbe14ac755872daa5e0ac63d189b508c1060e6f482b11baa050c6e681c3027a377c75585e509b21e740c18dd92a323dc41b988311bb9060e3ce80d5027a377c1588dd50bca050c6e681c3020a02ac184830d1bae37741109557078e0dcc3b58523102a37943a5872d12da060a3cec13d1bbe0ac46ea85e5028637340558e090f3a54644d78dd91e4f0dccaa38ddc8f3b04f46ef84d9056237542f281431b9a070c03e80511d561c3c388903f0f123dc47938dd90f3a0e7c6a28013000a118409990329e4f050c6e682b11baa376c09e8ddf09b2070c755807d00a21c3c81f85e505223c9c6e94f71827a377c26c81431b9a070c755807d056237542f290609c1304f46ef84d9056237542f281431b9a070c03e8eab06de41844d7c13d1bbe050c6e681050042009c05580d91376035c6f184e109ba37948d28de0856304f46ef81431b9a04140108027005602ac15889af01b226eca8c8de31bb20c2c87490fd050613746f48de506de37846f385d9234926be4d781431b9a070c03e813d1bbe3aac6f48ddb051e379c6a285d921a9290e2708596935f04f46ef881f89b237a2158c177028604f47038118827b050c6e680511d560ac42eb87f9027a37546f48de70e0e373c03e81c3103e1c3c3e9956b1bb2193c323481f856204f46ea827d0042009c05580d91376035c26f8de2827b207c6a282b10bae04f41b781431b9a00b41b989af1bba376c05481cb037a070c0978de51ba2373c273840f241e375c83e90530dde01ac23d913c935f050c6e6813d06e6377475582b10bae1fe4418836f0156376c4d7916f1bb126bea8c87f90286373409e837311e23772418c30d062237646eb9519258d207e09e81431b9a207c3fd80ab05621fe40a18dcd043237440de88311ee2378c4dd8ddb052e3764478cde711573fbc6f448318bae0c3413e83111bb237546eb95192035207e6ee83730ff7452c6ea47f9aade37a23e6d5391bc51d5e0a18dcd0042009c055915d0202377487483731ba90ac601682b10e43123423946499d563edc6eb807f11a90ac609e836f028637347558105003600ac06a80c5098e139c27184df050637946f08de31bd237540e5808113760dcc6ee8ddb05621e7c0ab864900ee3c846a2815d1ba1192623d84950c923512158c02d0a461c8209ec1431b9a3aac082802d027a131c27384e309be37946f08de3039602044dd90910a460ac4390c48d08e90ac609e84e71bca050c6e684c70396137c6f189bb1d56138c6f0808100a21c3c3e98de90bae379c3268646827b050c6e68eab005a006c055848d08e211cc29185d70e42378c1588d4504323dc407d8dd100ee06f413e8157027a3752158c2b11bb21c846f1802d091a11c429184730286373408285371bca072c09f8fe50eae05746e891b30a251d5ea8c85d70286373475591a91baa17b408b8de91b9e136c81042b1805a1234238955505611c86016848d08e2554c4dd802d091a11cc2eb84710a46050c6e68eab020a072c266909100fa46546e78dd50e0f045c2f645879176001413641eb83d637a2158c1431b9a01447558105005a161c185830d061237546ee8dd7039201fc158907b1376378c248847108e6148c2eb8e770c871c8433345878286373475581050042009c05580d7101654f406c80fd1bc635146e8815d037a04e482f8fe500021bd46cf8064864b55ac6ea42b1a0ca1d3409f91290ccd059e1b9826c828737a40b381431bb20c241858dd71baa0ac43a583250bae41f2192c2b10e96059c0a18dd9061637541848dd7044253d40b381431bb2044c186811501aa00b423c8ff923890ac60898dcf02ce050c6ec830d1bba0c246eb83c706163754110858701aa3aac082802d20fe1cb415881830c2618542ad84bb1bc1050e1928ddf028637540b380d5005a09f429e8478864b050c6ea86431a8a013c0898dcf02ce0c4c6ee830f1bae54642c380c300fa3aac08280ab09b21c3c828876d032a0c941fe83ff1ba245c46ed4325aa320c946f346438226373c0b381431baa0c4c6ee830f1bae0f1c6ee82191ba20ffca8c87570512374a0a1d5190b0e044c6e7807d0c86379426d81431a8a43fca8c87068f3b54642f28707a56a55020a1c58700a6044c6e7807d1d5641ec83c870f207e) (ReplayFast.packedGroup 6 0x11ae1588de300b602ac26f846a873f0ac46f1805b01560e7c6f284e108d7236406b439f9bce004c0598d451bd2176417d903d060b0c146ed42b180b6004c18b80ab1bce236406b82b10db611ac6ef42b1816635146f380132a32008405585bb1bbe139c271846f1bd237946f0827f04f20554158839e8b77004c235c8d71bd10e3617a9516860b29ec158c1cb1b99004e0098dd8830711fca9340138026379a011c21d0072549c12287470ded004e19292a301663514011805b00ba0ac46ea8ddf0902376c1488dd30072019c37780131bd1008e6f488d901560c140118dd50bea16ec83180d71bae060c186807f20fa37743a6918f2ade46bc6f24023860a37a446c80b31a8a02ac87480231bbe0a146e982b10e410a060ab814c80470c2c46c80210156202c27384e308d611bc2338de31bca37841c680331fc60a04011438d810202cc6a2830b11b202ac4058de3090619344dd804f2a4e1bdc37c86f30fa21f04308882b0d4237442ac85ed02d237340e584ef1bba104c1c683fa860b0c141924721816635142408039098e008405591b700ce378437784e50f36379422f94752a6a54aa182cde911b202cc6a280ab060a16ec06b81830e42377c26c879c8e4310dc39045bb860a23640598d450156035426387570f3a377c4058de30c9a16ec1108dd724b608746e9479d890238b23abc0b305623512391c43700611c3e17d907a816754940598de32a121262059c7fb1bce008405580b31b9a1c8c3878f351bbd1c3e17b84cb08fa1774a9087bf20f21d348ab40b385ee54646f382191ba206f40598ddf099611f486d40b3843237440de82f700a6379c3299519016612543ab870f0eda20a44558ddc8eaf13242668de124fe3792059c0811bc201f46e7807f1bae02cc10c8dd1037a0bdca8c849524fe3f848ff85230bae465413a836f0e4a3772391c2191ba200842ce87a51bc91c7e0e08dd08db73764329951909c637a46f086db044608ac6e992371bad1b6e2718de109ce37946f4951900420a0c36d955d073f120c1cf46db83960734aa7439f81020bec26388d5006610dc7f14389873e55440f2836f1bb2546401080ab2a1e37741ff86db1bb60e241c583811b9a54dc38f92748db737746eb80851b9e0f1c4248921076210921cfc15d2a69004e829879b073e004c90c46438102378225dc16d029e053429f9462873749846e7439382d2053a158c0e31ba20ac40b88dda856326ec6f180ab01c6374483895191bb2038ca948dd0830726ec6f180d901aa050e24b8512827f18bc178413d8382499a058ce3f1ba90086016813d1bbe060c6e78021098e135c26880b11bc900860108de881631b6c6f0402181620e4c6f280210306373c09f8dd9221a378c09e8ddf0c8637542f2839b0976050c6e68eab056206f46e882190f6904fe09e8ddf0c8637542f283931bca02c41cd84bb028637347558021004e0ac40de8dd1043246c46a295071bc502c625d86431baa04f46ef81431b9a3aac3ce80b11bd2179413a8ddd061a0c446ec8dd71fda41f46f187530f1249b47e78de08163035425d86431baa0e4c6f2813d1bbe050c6e68105015226eca8c8de31bb21d5c184813f1bd2375c39185e501611e766f4879d0306373c1c98de50ac237842ad84bb0c86375409e8ddf0286373475585e504ea439c6ee86150622375a3cec0d509760e4c6f281431b9a041405489bb2a32378c6ec8757061204fc6f48dd70e3a1ec441344bb8c8637541c98de5027a377c0558523097626eca8c839b1bc6376406a87570612165c6f48dd70bca199c7358826897704f46ef81431b9a148c3218dd5072637940c18dcf020a008401384bb037a072409b8dd11bba08646a288131bd237842f284330f3a46c46f195070ffa37643d0925d08263f94a27955b1bb51e7606180d51fb60fcc0c492b289771e743218dd509760dbc40a8ddd027a377ca9786431baa060c6e781431b9a0144755802b258e20446eb821d1ffa483c6e9925b05860ff481b8dd8902b050c6e686431baa0dcc25dcde90c86375409e8ddf1d561794830813d1bbe190c6ea85e5072637940c18dcf005a01fc040897d1bae378427285610976187c982464387263794321830f1bae37a403f8eab06163764a8c81431b9a01441898ddd03921c443db882720f6419406a8105015620546e888310f3e200471c828f1a8920c62918596904f060c6e7813d1bbe156c2b088271bc12056321830f1bae01fc755830b1bb254640a18dcd00a20c4c6ee81c90e221edc6f480d5072637940c18dcf027a377c40a852310263f6c6f0855b104d2056321830b1bb254640a18dcd062637740e4830f1bae01fc06a80c3072637940c18dcf1d560414055879f02ae40e40c482172286165a321cde90c8620546a2813d1bbe55aca7f4815827a55646ef481389ca4cf23cec3931bca060c6e7802d010237843b5c4e50db715842594643872637941cd81831b9e04f46ef81431b9a01447558021004e02ac6f191b109c2374406b81bd01f635140ae86430a46165c2b08de101021f6c37790491bcd190e1c98de50306373c0a18dcd1d5604143cf80811bc215847e7439b8042009c05580d91376035c2708de28727190c6ea83932a3255b21c9c1831b9e15ec1cd839306de00ac3218dd506260a0c3928dd700fe37a42eb81431b9a)))) (q (q (ReplayFast.packedGroup 6 0x351403f807d015e375c6e790732099059e030800d1b9a004c06c80b31a8a03f46e881bd209a376c1b7840d016201fc03e950c816300346e6801301fa37440de81011bc6036406280b31a8a013c3ed90330dde000c035879f08fe559a030c00d1b9a004c06c80b31a8a37740e480611bb203f46e8815d016255b4030c01301b202cc6a2804f001a37346ee81c903e241ec3a690650fb61ce437780c503d637541b98e3f20c2161c0b382750bae018400781831cee377c291912e83d707ac0068dcd1bba07240598d45050200cc01c8dd30447088c00980c3017e02f40598d4500420a0c2eb803128fe10dc6f08ddf207a379a140c1eb001a37346ee81c901663514027801301b207c43ed86ef004202ac819954d1ba20ac48d941f1802602fc010807f0102375c6f081f125be374a0f8c317016608dc14e80131bba07ac0f88dd1236602cc6a2807f1bae000406c8fb70bae379c329848300ce1bbc3d786471bd107c60598d4500fa373c000800d1b9a0084055815d2a7646820f5c00d1b9a37740e4801301b202fc0598d4500420dbc0f58dd503e201fc04080091bae378411589031ba60aec8d98dd102ba0a0215dc0811bc2004c03e8dcf001200041b7800d1b9a031405984eb2ad6040c15886ef0e3639dc29191bf1bbe200c4098de4856302cc6a2801301b2367c03342818272412c86741f186de00346e681c9002603640598d45009e1f6c83d873920ca07c413ac00d1b9a072400980b31a8a00840558de3236604046e88dd9218e0ffc6e7953b1be107c60068dcd039202cc6a2801301b202fc05e80211bb60e041c581f11ba600e46cf88d483e3088c91141eb801a37346ee81c9002603640598d451c7e0dbc0068dcd1bba072400980d9018a02cc6a2815d1ba246cc07e8dd903d646fc6ef847f071a0004005917f117507ae0598d45002600346e6815d1ba237740e480d9004202ac291869f102e09d46e785d7202607ac29b848d1bed07ae0598d45002646cc0068dcd01b2377c8f7847f071a1584321400d801a0c94009800d01fa37440808de303d6148c29e85391bbe379426581c11d560ac2006c1eb05020aec3778dd903e2375417b81eb0a4654bc29c800d1bc90aee01080ab057653ec0a642bb9bb207c46ea81eb0a460dbc15d85391bc90aee17b80b31a8a004c26b82b1038237448d9951b0306161c003918d0ea50ac600980d90e5907c601080ab29f654540a6400d89ae1e6c00980d901663514027845f08c211fc00691b30e3e1f6a0f5c021015616ea009c39f1bbe07c400984e7060a3792009c39f1bbe07c40098dcd039237743fc80ab03d5004e15d839f1bbe004c1588dd505ee00840558155029e0dbc0ab853b0dde414c13986118bae44ba29dc2bb073e377c0598d4500265464035847b086e11c215dc1f1073e377c15d8dcd0396554a15dc39f050314f46ef41f1873e377c21b86db1bae021c0f88de3073e377c02e8013015618441408473245a035c23890971bb90a0630881f11bc61fe41cf8ddf00260ac46ea951909c637a46f0865101020aec23a85d7050237e46ee42bb80260ac46ea82f72a3202cc6a2804f0ff20e7c6ef84e31bc2020438887ed03e2378c6f48651206a0b0c06a86db1bae1914309853b05751b6e0f88de30ff20e7c6ef80130562375417b80b31a8a546402792c724e6175c3e9861123fe37846f486150ca21912308c39f0ecd07c60f88de68b0306f46e842818ff2004c1588dd505ee02cc6a29519009e0084055881120c200141b7837320660a046e641f18b0207c46f08de9073e377c26f87f900260ac46ea82f701663514a8c804f0156193c2ed9155110e37740e481cd037e37346f28dd122a623ac88b4581873e12446ef41f1873e377cab282b10bae4b6c158839f1bbe004c6f481f11bba1fe46ea82f72a323f8429182750a7a37320f8c39f1bbe137c3fc81f08877463c6ef439f804202ac2c080b708760e7c29185bba9f6053a097c36f004202ac0ab812f2a9516060598d45002654641588dd505ee54bc3ce8de68643055c01080ab0a4604c4190439f8b02135c1cf8de48b03004c1588dd505ee5464396439f873e378c270922500260ac46ea82f701663514a8c90b71bd110ee6f4843b0bae02cc6a28013056237546e6839f1bc60bdca8c80ab216e13643d1847b01424b1c2958dd71bca13847ec922d11d510ee6e680130562375417b80b31a8a54640278de90bca13643d1897d102241843ed800502664b621cfc0130562375417b80b31a8a546423f84cb2a5e38b21c6c04f0fb641ec46a870b0dde1d34002806b026609b2190c14f1b990ac60098317016635146f4843b1bc60ac4a7f8dde85630e341588de9002610ec6f183131bba0c3c6eb82f32a3202cc6a28de709060c8413e8dd323fe0e7a1c6c2b11bd2004c21d8de3061e375c03f83131bba0bcc064805b2a3202cc6a2847b0642374c111951d1bbe379c1c6846ba31e37921c6c0b31a8a00840e6858100661c8a190c07f009e00e4162821f00ce1bbc37b87550eda486c85c838d06420f9431d87da88770ac41878dd71bd2004ca8c8de70c9e54046e990870c2618547c18de0873f088c0598d4505620c3c6eb8de90192016c0108de10c2a012c01884370876377c31484810bb209f465f42b180b602ac1588de320d63784235839f1bbd) (ReplayFast.packedGroup 6 0x10e441a479d8c6a0f4c19893248f0f08fc932476d8e961bf48b091108ecf42840a64765a94e12bc06b87578b1a51ba3a9d1ab0c5218bc7e3474780fe426229dc53b1bda37ba39ac5af26bd1cb607e82168e4f04cc1c54723962215cc585415d9df23a640ae8d8e8e430c4c14144538442114a38fc3d912691c3e88281748def405c1bb420d841a1bda2e3c23f0fbe1dc499b85c68e1715ec2d047018a7236aa37bc339085d1b6e0de81fe8ceb057476a464582be2312321c5391ab519063668f1a8c23169434386748b770d1c962458781fa238a2c0c05d1f4d15060c6819103ba158a29dc08b1bda3a3c1658ea2887f10fc23844a78626458a23bc0c3268d11ae34a86c088c3077c18983fa88831374259443b808e06d20bdc08102f5109e0ea94f90429103605e80c704290e9e30c878707910e7e317920287370d2c6c094208717047c0b08727202100260048d39071618343038d36871734e41c58d3e871b13dc807438b8b8634e46a04389815e18347e1438187765362192c7650b8d0c8e0f188ea8643110425c430587c207b492142bb8d920cb433042b187ae517213ac3d123e106ce3428be30d0234440d988eb1a2a4e2468786090cd64ada0d9c1b316621a04688868517c64e2468786831a0209d4651860d04fe461463883df0cd650b45c5834b074a09ac5208e47283e07b411b918b158506ce3408d110d0a2f8c9c48d0f0d06340413a8ca30c1a3e6c3428be3230a31c41ef840303ca0f7c3428be3185a19b415883cb02ee1a0468883f907ee266c3418d010b92066c56183db0366026406b846f26190ac63428be30d0234449c48d0f0d06340433587850fc237d4a12428187b606c213ac469261909b62dc846d0be109ae1a583a7028d08ae1eb91f284470f5c1289134840313dc66b41f1958615dc66b4013802638ac70a82c51c4507ae35786b3084d059e75a8e6d02b636a209cca510ae628d2097c1dd27f9040e0ee9012816f0f641b540b3a0da25fa058d43702e902be30685cc815722542e4406b8c6a09547834061899a07343ed403381d21c3a010c3d50855001e26680e1097e157c0c0873520ae1edc38084a7000e0242009c0131eb60b24796401385960b1c792400d81d645e2005c3d11245002665b924f19863322002c04928fd000e0018dd52ad600146ec40039c76000a002cd4f0007004c00280032a7246ca001c0050166002c0098103004237846e8881f1bbe00346e68d450012375400186ef0e36414c2488fe123fe148c2eb953f1001008626a8de8800737440048dd5001a37340598d4502ba002c0098103000a207c6ef80d900c612440018fd11b1a175c29191a91fca2002004d545001a37340598d4502ba002c6ec80090026036406180ab219e1bdc3b680211bae3a348808ddc80431bdc3b686ef0f5e002c6ec8009002603647db85d71bd2379c327832305861f5c30986408017001400981010f990026002836f00123754a9c800d1b9a004c0598d451bc646cc0808dd10ffe3762004c36f016e00346e6801301b202cc6a295391bc646cc0808dd102ba41bc1c4876d1bce37a400995391bc604046ec91b31ba2207c6ef864f09b620a46f293ef1bb900160028dd500c200346e68013018602cc6a280ab001205746ed8dd1070a3d32004c00d1b9a002c2c0800b00c200146ea8009016209d46ef8013236602cc6a294ff1bd1002e03080051baa00240588dd9001a373400980d90166351402790330066000c01c905f1ba60dbc1114009801a373400980d9018602cc6a28021015601fc03e80af000200246eb8dcf00c608ac93086ef1ffa4b7438d862f027253c4205912c800b01840068dcd0166351401080051ba601ac37a873f1bb6002c1fe840f1ba206f46f8882d032a01f41cd400b8166351405580051ba6087400980d90186018403586ef20a609b41b7800b02ce37648808dd704de00346e681eb241e09ac0e18dce801700346e680051ba6087403586ef20a609b46ed8061002603640598d45009e05740978dd10fb6103c005406b800a374c0598d45007200346e6801301b2018c033815d1ba2367c8d94005802602fc010806b03e21bbc00287530e9a40fc3c4820100fe02046eb92df1bc108060598d45002600346e6815d1ba246cc06c804f20f63a041908de5231e377c23f913903050016009800d1b9a02cc6a2806b02ba37448d981f10dde012c00280fd1bb2018406c826d025e23c2002c0b31a8a004c05f80bd0042086c0028031030610dc6ef41f180c202cc6a2800d1b9a01ac6ed815d1ba2103c00980d9009e414c00587db025e072c13690eb1bca086c6eb8ffd25620b6c899400b80fe01f40058dd71b9e41cc136406b80c200346e6801301b202cc6a2828107fa01ac37a82b10e7e37440de8df10aea0802035c01301b202cc6a2806300d600040f842b1881e376a140c1671bb201840068dcd002602cc6a281eb03e206f46e891b300d61bbc82982811bbe541c6f44281802600346e681cb1bca031405f80bd0042012c21b8031043608a413785410c2109d60068dcd039611aa035c013001a37340de8dd12366072c6f280d901663514035951b087507c60b38dd9001a373400980d9018a02cc6a2804f0fb641ec81992c90dde1d34002852300d609bc23d84550bae11dc6ef41eb801a373400980d90166)) (q (ReplayFast.packedGroup 6 0x27473683571ec206340ce8ef103a2237408b836707a2090c06f803b1d6a041c6d481291ec239b406f8357013a06340ce8ef100d2237408b81d1031e00b400d87071f0a12d42e8844c896b0d9c1e886b3005a3ad433e8699096915867c885611f1912d67b08051096a3dfc0e482ff09b23e5225ac3fb0d76035431184b50ac51c1e08b802d003628248cd947709ce1c1c22685d1278128267f091ff264e16dc8c0481f8de6207c4a48da8903f074416cc0f702de083a121c1572136059a0c6c2c701be39b401d8eb5020e023c37f87170e9a04940ab816727c60a2424a8f431f263e14110881e813b39b475a810706ae3c240ac81bd013a0b6471840a39e5e0da488882c9069a3dcca458f60813b28241e883d71e1201a41ab86e31b52011c797836923c60d3404e80c3018203cc15c83fb1ee63d847bf83ff0485027650483d700d2028a023c069008e063404e4a099cda3ad4784806906ae0db45048e31008e0634128809c941306f40ac810705b300ec0d080dd024a1c5c37f873d228d063603480f11e1239b40778da902be00dc0798f7301b20d5c0c68eb5234e3bc4084819703760494823871907fa0ffc37a8f7f210a0e447a1418d81e23c2473680ef1b52057c01b80d906ae041c0c6812988f6019409486f0831b030c06080d901e63dcc0788f091cda03bc6d4803702be0b641e8812d02ea06344eb8a0903e6287216cc1bd1cda041c1ab902506ce468c7788197208e0ff41ff83fb1efd063607880ef1e1239b40838da902be00dc0798f7301b2031406080c306ae0b647b0807f05ea06347788197024a1c6437a8948831b013c0c6802d1bda1bbc1134ded837a1c6c3ed926b0a4611442388f84844f00dc071815f00c501a61ec8367069e0db41139213032a39b41ab80691e1237b46d4803701c6057c03186f12086049408381091d6a3bc402c88d5233a240c2b14ded87b20db41288dec80d30f641b6825100d237b68828df080d30f641b3834f06da065473683571b52013c01b8ded1d6a059c08381250e261c6437a806300d2252405380db01423dcc718925b050a020c7b08f431c12505a6f6d2131bda05a4a414ded87b20d9c1a792131cda37e40ab8dec9bf3484c94280591cda3bc4084807d006e013c1ec8367069e0db4113819506ae04943898df901b603947188f73008e0a1492d80311e863d84704c43124f937e67368357006e06547788109214604926f8c3d906ce0d3c1b6921306ae37c47368e310cf2065410c8f0902b237bc1498f729be33ad485a81b69bdf041c06f803b024a1c4c38b871b0dfe023c1638f611f8e40647a1919f1efd37b60af814d03a63c226f4c1010a31379e36486609bcb0e949094de38cf219ec2f94de1846e42b26efc6011a91377615a85bf2955374e2df82349a831ac43598f1a8def1bdc2014acd93ba3502539c1dd031d1e061f087811a71277665b89dd14e6374c5668575205e15c40d94acd94e627746e990b10eee20946ee83db1bbe2b343544ddf94e627746e990b10eee20946ee8cb707b61acc354903111b2183c2b68ac511562b226eeccb707b637746ecc5751bb1377665b83db0a922ab42b88ca294e732dc1ed83d714e5376e0ea91d893bb32dc1eb83db13ba29ca6eacf290d512b363068607159a01ac56749dd8a9a2772292c525080527764ee8dd5196e0f6c6ecc56d0ae62ac26ebc573156d37562ba89dd996e0f6c6ea8a410ae227726eac3db196e047c561856f1565374e65b83db1515374638482e69b9f19ec6e6c1490231367e12382530061363611685ed04fe0d52544d4a9151136262438c369b0330f43018c389a9f52a460d8d458aea2a226a0c54b07b64d7269fc5730aee2b4a69cc3e11d8934de72e8db91d15330e6618f010c9e3c5a661c6530c9a3c1265bc6b1290d2e5e96e82e697073a6ca594803900631f456881ed149928565278a1503e6278a550cfb70b311d0e17a874294f7076c8d14a139bee278629c91a70ac926ee33c94dc936b0454aaf49af8cf619e496e85f28323045c0c8499b8a9a154c23884e70cf2266c362492d8c1e24b2100c4fd0401266e2a685531fc211c4273856301a6031406a84750cf201749858e1d0d62032c225899a8197034c06a80cb28c20fea4cdc553089a011402483fb29360dfc1c781b5042a05d2414c1bb10511d4e2db87528c8b06ec32248bb805622ea455c8ab11d51cce0e28732909313449464461892221221c8c39108c109b634d826c83c3074c0f0439383a60e4a4b3c3bb29cd24d61d592bc9247036c7c34921806a42ca478c69b12cd10560cb841490ff016c43f48e98d2e47da471c62b2355235e03d8ea091ab07640c9404380ae010a194c6330651231634785f2883f1a0420f48bb803651c2455d28b2631225607291b6910f18d4999485186a24d9a424c4df219120d68eb947c90633a44150482d81e246ea415c0f125a104be2b0812e905303746c448278386429a40fc2f72a3d205e16390aa902b012421c844c90174abc25388ea9007200c0f781f91541200e4f08a128aff15fc46a4801a8063ed2385c7d90e151ffe3198fca8ffb0f843e647fb8b1e3b9a3fcd3f50b891fb63478f07050e42a23f0c1770ad11f4e1ed91fa8fa32e0c5cb47cd86923d923dbd2410d491ed634785af1e0e4e342f947b1a9c61e963fa8fb88f47) (q (ReplayFast.packedGroup 6 0x21bc743454fa77a153c42043758a9e2722026d3bd0a924ef42a880ab10da4ef440b8841074a17241ba804d039e17244368885107204cc0fc927910e923e631a8fca8a9f0ef42a748a384a202da446c5e51d9521f625e89b290f30f84a4c8fb890e7180c4e048538c1217f44e440a981520192420d3bd0a92033443680bf042e45348fa8869039e214c0128fc106ae206c4208783108a21cc1ec81b1108f05dc69c884690e7453443685c90aea20e2436c5532779210642086992249207e9de88178a9200923aac3732479155e2ba887c8a9f155c2a780248e6718cca65471787be1b6602d805910ad151631c865489b716942fe85c4839f073c2e443b780860efc02b805b0aa6155484780a125c2259447f895f215e4d1411b89a51145010e1df83d1240a09d442190250cf219ec1a782370aa615542a683b7282e010c4cd83710b9202ac02d84db0bee1a8c4c285448bef1a0c34289048a8b15d444644db854217dc19d8008876f15542a983bf07a240942a283b70db2136a387c1290c122ad2383ccb50c1634d236cd2050be319ec33c84370be10ede1df817f04ea095c1db85550db24d72381c58f0ac91b6613a8257077e05fc1db854d07a2409436c86830d0a267236cc27504ae0efc0bf83b7046e1b6237fd4c322c908361df820c8db3492455a44db8012136c19d941102de0a82323c647180a13e4609464789ea13f4611463b8ae630121dbc3d1076e40942a6910f041206dc2dfd2170e1d15861db817e8a8b0d34902454386920d1c5aa450b8c860ea495f44f18c7613c432a44db8506030c06a830b254913561fc8e3c833334941538c36832f065c0ce81991cb5065e00181971c1512d665c8d3d2636350a23bc08525cd109e98583fa878f01ec0408e008723133c17d86510c8d0d8e03f807b0102388217ece8b1d760ffc75742e3899e194428542d983923812156c22105fa0aba121c62f0b7e0ad4311418d9b7a36920bfc3d711f104a669f8abb0aea33a2092c07d21ad037e072804f05f6136481940a39e521a8a04ed30123964eca034c5bd096218a2029ce610005011e736835700d202748d38ef1021204a435883d707a2014c1b791e3008e38c401d819d01be049438990531d9e4ac41c880a31ec1037e8d38ef1033a00ec35886b302ae037c784815f1b520a4c7b98f930cd205fc7bf83ff1546193c7ca417fa5620e447b087031e85037e8d38ef103a63f7c23b820f1b52496406c80fd1ec23dcc39988171efe1bfc1c8874d014743ac7a1405382520f441eb86b100d202748d38ef106ae39b4051802b005a04541b480471c62014c0ab80df0752190c88d40df82ae1b0c35f85451ab5014e0ce803b02120494389872b00a63dcc92d82ad1ec2077c8af8f7e80a70674084803b024a1c5c389872b01be06341638f611f8e3ff47a18f7f1f2a014c0e28ecd09b613547688f911f1a156c49d40a382520f44034809d234e3bc473680a3032e06747848e3103a603c410a40a382520f44358809d00d205fc0ab80a300a621e4439886d1e860f841c88f7e82ff05340a881df23b1028e09483d107ae39b4034809d234e3bc4084835701460da40238e310076090c092818d0e261c5c39582d901a206e40ef925902fe3dfc1e38f6085b305541568f73058e3d841128ffd1efe3e540e28ecd09b613647c885431f090ab692d8f6122be48c47bf40a382520f441eb8e6d00d202748d38ef102120d5c1b1834d1e5e00fc09287130e321cac37a80a31c621b8c6d4923f1ee6522c7b0915f1efe077c91840a39cda0d5c034809d234e3bc40848f2f007e049438b86ff02520f5c12180a3031904a67368069013a469c778805906ae40941b68367250a0d3c0948f732106496c1428e311ec23d0c01d819d0442014c1568431282d0ab6084807d0db21b74397871922be04947bf815703be0532121c0dd01b63c2485a8da882530db41288128831b04240ce914e825340941b3834f013a04a47bf81df029a055c33c836d1cda01a48d38ef102120d5c02390191c623d8401d819d01be0b1c8a7412986ce0d3c1b690251cda01a404e91a71de2042403e835705f2071447c80471c6200ec0ce80df0e663d847e392591e860344029814d1f2a055c09287130e561f6c8e1818109b23e342ad8fd31f090276094809d06da0944023409d831a3dcc094809d1d6a01a41eb83d105c644643718f2f23c6006c6d4816711ba3bc412184271efd090e91f86ef0eaa039471a8f431f8e3d8410f82c505590636094809d00d2420c1b6836923c61ac41e8867924ae1afa094c09d00d239b471881291e5e0db41b491e307ae0f441a7834d11ba3bc40ce818d1ee6522c7b082c914b6297452f83e124ae3dfa0c6ce6d1c620274034812906d20d3c46e8ef1033a19e41b683d107ae478c7978eb506ae0b2c6f78a5b14ba297c12183e103aa3dfa094c2511cda027475a81291ee6496c1428f611e86063416c91871efd0b660ea8413061a24a41fd418d8526059a094ce6d1c6200ec03d809d1d6a01a41ab80df025208947e392591ffa3d0c06180d105e63dfc7ca81c906e60634778819d05b2055c10842d9820e44dc82a418d813a39b475a810700d2468c0c7836707a2090c82f84d509b61582094ce311cda027403483571ec206340ce8ef111ba074408b836707a2090c40f82d900d2) (ReplayFast.packedGroup 6 0x55c1ec8bc5237e34fc9ef834d069e350c024804b289a0db26a1c3d9122a40542b190129a7f0f6417482ed0136113440a802d21b2158caaf83612902011c75c8f971eea39bc7c48eed099a03b40e5810726a534f61ec86b50d7a19e405b8367219a5132652c3d9178a0fec06183df273e085c0db88150ab2158ca409227133e4c7c11b85a3194a32e6a0f94ba994b32f46288cad1c92287a21fd4e9087d315e5bb90a516e531561538ae6982708fc58b4bc583b64ec212ec25d27e51b662f184030db21002509c58f0d85265e2b68ca490970ce44cb44779096323a00bc01708ed1bfe00b86fe9413005c6cf40cb802e032a3b2c0170ec9273e00b90f48563005c15849c9802e364a1cdc0170735271e00b906a800b005c00249c5802e488a481c0171205270e00b90089383005ca7649b3802e51aa4d2c01723a9265e00b90f6932b005ca67498b802e43ea4b2c01720e9258e00b8eb692bf005c869495b802e530a4aac01728d924a600b9478924b005c987491d802e529a48ac01728fd243e00b948e84c7005c1314909802e519a482c01728c923fe00b945c91db005ca304885802e505a43ac0171bd521ce00b906290df005c92e486d802e497a434c0172381219e00b91b090c7005c8ae485f802e400a127c017049d035e00b80d68063005c01848578c6622aa429c62b115521362de931e909715bc6514847a6864fc45de911f16dd21167e08c9c90830c443bf483d9fc217ea41cc6c92401207e36487310d7a19dc34c8565241e536a40bc69714251f660bb8e268eab10042e3878e874f0a9c1d34753a64e151a2bcc3491a720f849408f5d0806043c0cd81810e5615e238bc3e10d0a417437292430db305dc18d81e505022c4a308c7770c21190633c867b069a1dfc7fe94da8bef0b0418886be8b931b2439945578b6e53022a7c3e12281145e1da817e89e730343048c1288b708dc1c0441d854e3eca20bcbc50c122f1a202cc550c12315a1dbc5370be90eb63198640815745ac05594da86eb0174192865e86e7005c31586c90cbe01744578d570c42457433b877e86e30cd402e4325802e1a64767915d0d790baea7592c11fa61d4a13ac5b704e309fc98241cf8ae6328a0d2c695272a46aa0c6c5770ae2323209ac017124a00c2095c9f3047e287a067c0bf0cf903362b98c92817f005c85d40ab8b7a24ea050c2a50b3101763158de680b718bc35a40598b6e188c3578e1c80af52740db404da52a4bfa00bc135002d00962d5917c802f02840268017076a073a00bc0a1039e09c40268331002e02fc82d802507aa0cec067805d00b6016402b800b06da47840db8d990826172493880ab02ce145c4c5827100b6016413a8856815702ac434812b0db22112050c025009a0f5413880170142107420b920d036d02864b28271009a0cec05583170142219c42692a90c1e1964403881d0d461a1484788448143028413880cf009a0cec6f485c912c6063420980cd2189063602c8057034a063475841a592ca016402d839711fe1a14138804d0676258c0678de90b920c5c02e8057034a3acc74c8d6d1d6a0c0c07384f3216e3fec3db41a58b92016402d839711fe09c4026833b12c6033c6f483731e86033627c8954804b00942e485490aad0096055802504e2013419d80ab00ba016c02c83b5001647a48f08d99019a21a44e78997123a271472b813310a6104c38b8eba819b09c402683b507a20db402d805d23c2366406691a3046e47a400585f704ea06942098f810e2e243c1758914834b09c4026833101560c5c72b8ec1107a217c43185a5064a3b640d28e5c825702ac138804d0676219c1da805b00ae182414f825910bd02ae02683bf06e204ac055427584b2013419d827506ea21cc13ac5ff0c12271a095c12b04e90dd6026833b04b2270a13ac55304ea013402d805701424b841d688ff12b60a7a138c37504e2073a1bac271009a016c02b829d054208dc1d594a284eb0efc02642738da247e2138c04d00b6015c1da82a0839f154c40b412b809a09d412c83b6815b05dc69c404d90820dd40e7928b10da02b443186810d4e206c3c1804d019a04ac1ec83a5108a211c9cf41318c724f5a095c86d103d02b60568497277902b60e785c903f2033443680bf042e02b41ba8909004a09c47e088230fb204c4295812b0b4104c602e8057109504ae1ba85c9039e07e4484886d004a09c47e088250f2e02b409880cd017e085c09580a100ae132c202916d21c636e472e4271825602b41ba8841039e0e943aa890482c3132c22d412b815a21b40e780cd017e016c02b85c9042e07e46be815b1ca502e6259855b030102b602d8059015a21b406680bf10ea085c73f40ad839e20e413880ad017221bc2a7804d032a0284442881b10461dc43748161006e019c37786f120a6410c139826f001e087499c812a910b4a2c1ba93bd1f8215244ca427190de153c1ba886d1082028406680bf00ba016443a82171d0e23b474182911cfa08744428fc11f7e09c2442d0c1039d21d641c81ce90df073c41c886d019a02fc02c8057042e35922a7c1cf0a9e20e60fc85c88a9f21b406680bf00ba01642a782171d0d153e2ee886d019a02fc02c82171d150dd69de928b10da21040e780cd017e017402d805906ea153c4348549102e172410b8997074a07e448e81331cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c2ac43cd8b16389c1e686c0980b1b241ec873304ba156474d82e127b902ae80c80aa83bb07743f4472783de1c9a5dfc3bf13952dc613392c096db04cc75c4b1390d20b9a555caab0ade2a9a586c695139219f2556c57519692aa655689d7080a2aa23f4c7e913f715dc2ba8c8e932f1a342c7859122763a6c742803106aa52cc50480490cfa4a6430f82e70e520c9c1fd493f83c64e4c1fd48178c1204a23f4caad0ae62a9a3e5c58b102d1c7e1b082490232271238bc3270666035a37fc6950d891b660e981528407164c06b41dd8406077434683d50d961ad436c81b70092113490690d9004210bc1f883b929d11b6674d83d510c2082c36c81b5198a1a34a4e858f0dfd1b66105868d07aa1b2c35a8049219a113439490d907e2103c1b694e88ac30fc48e4895a85cb1a5c2c986bc80af015c0da420383ba0f5436586b5040618dc1ea86cb05ca15641ea8209036e1b2c106919685cb1ad478593dd290e0b86a4091d92025080e0ee83d50d961ad410186970ab2082414081b701360b8440a844d085600b435d85632901080e10181dd07aa1b2c35a82e5290e156410481b701360b84226842b07e23a12172c1dd07aa0b940da81b71d365272172c20303ba026c22691851d09080e0ee86cb0ac20974a0c820284bb521c2ac420383ba0f5410181b5036e0744a4e922704ba5332101c1dd07aa1b2c35a82e523990776101855503ba1c1a292c573189107760ee843089e70a9c31c93b30fd24f5a0eec2030daa17b436c82030c761c5c2a581dd0e3e0c6c11f854f28362ef44fd879127fd07760ee868d0d8e152c2798cc483bb1a341ed81dd198913ce7e5862f09e605dc4a285690cfa53a49e944f38a4a13ca38fc71f16210776a248e85089a077400d90128eab2ef42b98bb68e3f2b9c586840513cd1c5e5b78b4d13e610142a58b6c8c7718ec60546d984061c7c2a583d90aaa3314a2486d90e0f31242b98c4e8db305dc279863b0a4b15cc5db8a1903f21e02279cc0b143a2ef464e83e11a724a0c3e64417981a31446568bbf193e287c202c3e103f23d5c3e642038406101420b84f30a4a002434a8cbd197631445b887070a9a327c7e08b13103620941d887830f2e1b648c783df127d1c1e38b8cac882f101410185ed231e324420b86a910361f7c24385c50b461c1c2b9827119251c1e34c8caf04fe17ea20bc6a910361f7c70885cd046e1aa4412879710361e0c65283db0e0e15cc5db8c95180a105c62447079816313c5de8cb1082f18bc975440584061d5400484f31bca463ca7584b5132e1f2c20b84050e0e381c9ef470787b251243838177016e34e411b8b73a63a1e124cbc3d904a2259c383836a8eab080c2f6875519221aa44a3c81b0fbe116e22d85cc8eab0f642ac87070b164c7c05b85a3046e32e238bc5590b16265a383d4490ab207742c592268407080c2f685258a4a1c1c2b98c988a4b1824218cc970ae632ca1e6c17707be1492101c4310d320f344a38ca70eaa080c2b2817719221aa4243881b18ae1f7c3c18e11019a2dcc2b98c950e2e30125b9cc0b19621c5e8e782a51ef503360668cae84072dcc101871719c1080e1ed86990c5e16dc8d5867d102a0d4c1014ca7981a32f465d8c5116e21aa440d88250f061e5c36c83df0d89251e1e685ed0ab210c44a3946f0ac650fc5bb87558eaa329662b942d0e45324664c85731969315e5b78b6b8ae62daa5bbc3db2276240c40a81b7289e085c94c80fd027d251e34c8ce1128e1c5c2db94591a792dce6708947890e32bc2b68ca68bdb32446564431879a17b421889470d2a3a1422686950092012c0228d3f0546495c3624b13997a32ec6288c9f177e2dc47e083e1103620943c187970db1251e34a8d7c8f9732ec6288bbf128e2c4a3aacc1516ee304c2dd47178d52206c3ef8e11287510c62f683cd194a19dc33f8b7300121c5c2a694331f121d5462b83db046e32fc0178431119a3edc1418721064e1f2c36148cd9e8e23347cc4cbf9b263edc89d844d0506012419382e696e7002438b817102e6315c11b875507b60a046b2944d227600b421c856320260344141829d05c20b5c3138ce1090e4d5465f475598ae304c2438c0f1982314c5e08b1516e60f8418d87549827304c5bb4d6587b635b4a264c5798ae16eca158c14994b0f342f68e851aca35f46528d93853e01b42264ca59d0a32926bece8502e234fc6b6c0490899359611687210d891c5e6068cbd197631445df871716e134fea4986bc9a7b1b1435e94810d622f149cf4c55853e34fc14d45ed879a156434b8e85194a17b433d8d650ab21a5c62a8d3d08de1b145e283fb06264f022f6c5590d2e17b46b2c6b10d7917b62ac86971d0a0f1462a8d3d0bda350e14f829b008a34fe07c80769a7b11cc8e280d501a60fea652c04b0899315628c85470ab11ade6d58db4879b0f3435b93df069a0d3c62a8ca4998703048cb4ca587b20e0412b89031a86158c060905b040531561e689670d6f47142ac4519a90636d21e6c3d907be2f146f283fb0d6e030c06a831306220c3400485190d2a38746f192c10be61abc9ef80b706ce12d42d1948d1e424e7c11b817709e632942e587dd21163b1462a83cc994b32ec6288cad143e07e466144f389e6305235bc3d9178a0fec06180d505e60c441868519194a34f435786b70a9a) (ReplayFast.packedGroup 6 0x323c46c844b088a23b470b8cad194226940a4811902ee1a6465185a31d9e0f7c62d8c19194e178c3c28783103a1e3c35384010d02193c6284cad80de236426a88e92306273c5544ca7a6ea30641a3928f06ca15cc652c56f1661328e2c58df699430fc48a14c9f87ee539264dd38900dd30562228c14973f2e542b98b8096eb2dd430193ae96eb2dd43038b9e992f333c2b98d04959f15cc2bb8ace992b2adc2ba8ce4929709644a54c9384b244d2647c5b10c5a41b45b9936112061882628cd2d0ae633da208c25b049600c2203c4070821312e3f48c498c1e04a260ac5af089626ca609d2dd05392dce2d89458929f0e941a5894e962f277c0f681f31495280630387e1962e2ee230cc8d90baa0dd622589a484e70cec13941998aee3182037ca0100de1b2434c837516e61f8458f812b1bca1ffc2a48c111a46349459e8d0319c616ac0cc856f1a1e1fec15f8fc110361fc430c861d225e125c2ec84bd1ed130462ff8d2b172a2cfc3938c38963f183497247e196e601bc1ba8699140230446f2854913ae4fec36487ff0ae6345c6668b7f183a2c7c3fd8fc110361e0c94c87e1213d275e2ff86c90ffe15cc6678b21183e275c5c04c11940204ac3068607181b15cc6764b7396e62ad21bac6c911b218ac1ba4b738bfe28045b98bb8980f138432f4c058ae630725dccbb9159d2f1e2b98a2e977315dc6724b7394022d662ff8b178aea375a58ac3d526a12c2e10283d5030e06c2578c02f057107ae36881eb0cc108ce1198624955f3df42b2450f87f20fdc286c50d0a1e035a556c17102d20e72555c3f701ad2aa63599490952b2b341774a8786960e1c1b34a77956a18343f44a4590c6197a511c5f50be6139ca6b4a0180de280413f83b7255d288602593c6940328040374a1f88ce17d2500c27f0d3a236495788eb07f20fdc2f985f50b72139c238940d01ad27ce5b7860d1725279e4cb8c78919f509c5c9416383c6035a090c443006101be03781210c1a04aa037c549024217fc304806f02c634b2037c1210c1a01bc09543a38746484a037c5530242205c8c281210c124b340378c7f0ae63192037cde50242182403786e9a7522e62037c1210c1223640378d091a6230f43418fc10b4e0d1c40d87510afe147468a406f8242182446c86e900de208e2b98cd280df23647e0881b104a1dc43cb856d203e0f7c0378237215a15fc61946e98ada15fc522439b8d3a09fc1d88673119e0e6a339c353297104860908ab51a4e180c691884711b215fc54e45f9831204622bfc8510892110c01889b30b6e22ea090c12103bb15cc6784121956a37948c28120839b012c89341218242058e35085731fe104864f38997156a183c0ee893f04fe236409083df07f20fdc06b942700e6058c11b829d062e03cc07e84010f1e1e0c2b981af02ee178c60e4163a4a627cc0f281f90636281c4f7908d07b6026498a4121a84e183c0ee854902420734298806f9f82208c3748683282a09fc46c81f926220c5c14e805f00de058c476812d23c914c62b98a2c824309fc3078237024207362b98ccc82431a0c7e085f91036206441188250ee2401c374879706b242b43398343125e281c8f281f903ea407c090812d262214c40b18319039a15fa4f9cfbd0801279e307855303b9265e2b98c5e927f119c98648cf84ae252a423ccad0c1e349a41ed37319611e8e0ac90448e9b0cec86486628e671d3483e4611896218822f6c28d05d1172e0bb8564882f3b8c27191aa831b20f48d5412b82561a346bf818c857f08c415f438b83da0e2a055c0ab0efd06360c681dd02561a349a193f90a96105c2f6927b0ff6172c4e786108e4f0d1ca1446118e52198c1fd80c30a250e9e1f083a68bdb4d0c9f8886b0a9617b43818727189631345b08c5317562bfc28e83470c224cea393c54b27f24d0c393856d119e326c2028a1a8e4f2c446578ca3193a169428e88468e074abc49f88ea8bdb2d645d08c111d3a2bc20c6c1dd02564d0c0c645cb8b224afc0ed8564831b0774095818d0d921ccc93d87ff0d1a265c35e418da6864fc436487ff0a96172c9fc818d152a2aa453b45cb950e2d646058ba1180e1c9c9fc8a008257172c0958aad155d04ae2e585ed162e305465e812b03ba1b241ea8fc92402326466383cd18261c0c8c28bc68e070a9c5b98349079e05dc4f38cab0e061e8c2b449e78b4e4a6c9b187f28bdb04aca7081dc8b97172c8c2812a8b97077409585ed0b9653843aa863b0fd21b241ea920113ce315c2b993451615279e1a489f316dd172e09581dd008630143f443cd80863012095cc910bda04ac2e581dd079a18ec62b84870a9a279c4fdd2af231e17d413f880a93e72c44a148cb093cf2c5465089d7847e3ca47e0484f831a2aaa1e6c1dd0d921ffc3f4412b8b960f340ee8a010256279c36487ff13ae15dc50c412b93e6213c50f81dd025642b4852876f1442422c47588ab07be18ac8a282a71445172e4fd87070bda0f342e58c0d0fd215340ee8e0f07b22ee4353881b0f064054243817718921a54957880b27be463c85e4c49981e34e45e04c0d8b9207722e5c1dd180a275a1e6c7e902ae077460285ed1922303436487ff079a312462b823f215a1dd43bb87e3104a1a9c33585ca98931b24605856d290e30221e6c69715fe2b745888af103f215b41e68b0e981b)) (q (ReplayFast.packedGroup 6 0x42bc11b81f68ea3208c68441f7868a1a145428291019a04cc1bd82670ea215cc678934506ca126c0fb47518d0a2a145fb8291019a23646938c11268a1a545a18331068a34c42d384490886241c11b848d09364f3c14e803104ce22ec1bd8d150ef614743a8485791b203345fb8291150a1a9c40d87df07b201b45ef8449088623fc442823704a222ec42b83cd248e4dda549cca117e50b7e16f920a950b111c0664a6d950a2b645368aa3259e2a4a387c0cd088e1c3a624c7092489304669385ff1a5930362b68ab2884f13842134bf7852204a25eec6830d0a2f725f0c6830d0a2f825e7cbf318fe15e461e470f85221c3a5acc4490886094447f486390c61af2148c2910c660cd45ac8bb98d9219a25acc497019929e62ca911a94ef1a143408bf693af42b499c8ba685232d6406685531772152414880cd088e29e403682e10d4e206c40c87830ef2275c53b8c0d1822340c52487fd18f1275e53c8b59019a111c03689d70ae627741b28bcf18be4b3c6774bb9819a0cec2d0c4970cc5146e28d85a096b303342238a7917722d6455a4bb9956a17fc5dc4a398bfe28e2606cc370bfe30e2170c68105c10a4646c83d91692125c331844908860a4447f4bdf876a2d2253bc06d17de17fc5f648fb94ee27ca0f5c33b05460a8447d831303d52dd653d836696930f641b38b1f8892110c4844ac9974a15cc5d14a7fa9b2095c53f4abb8eae50fc9bc4a7f87b2255253cc06d019a29fc47592af03c64aea4f9c9f314f116e695788eb03c61a5440583fb0be617d418694b50b7211a47e682a094ff2aec0664a7994f215cc53f4abb91d60fd446c833b07e62806286866285c31a0c3428bde819b0b8455d8a01019a180c2184abb94022b2458f83db15752c7e5648b1f0c625354500844508962d2446c863b107a4d8401888bb18b61f5ca1e4b4980da23645db93610ade00c445d8bba963f28040954ac98fd22806500860f0c0e0b846284a0185c2280458f86070c1a0f6c8c18ac8963f28041708b1f0c62535422584450c0e01b446c9361006222ec5a4937516ea2fee2b785731a212dd65908c610fae307a5a4d39b17dd2c7e303860d05c22b266068b1e88ef1b2423b4a0185c2280255dd183025511de3198f1a85c30b840958abb08ee241612c884791b2241223bcabb05c201b4423812b0b5e1a5423b867d29d222ec1aa822d0be511de65884768b7f0efc2df484796ea211a55dc2e10fd1211e170812a908b211455d856f159121162bb857119bd08d613c8235108a0af21e6cd3b17f62d2462287d7190d0b86423806b079a0b84307806d10ae183c1e682e100da312264dc259070131266508ca50ae633ec59287d718c90b8664d88470d4231241ea86cb0ab216bc172931f253223d49ee811705c132962b98c22994315cc5ea4c49879a312264dc3cd0c1e01b41df81290b7f0f542a68209036e16fc0d84847879a183c30681dd108d312e31b8fc8980b369c6d484811f090f3637683cc96eb23644ca4a818aee15c45e543cd91b226541e649f38aea27ca53bd0af26ad16362b185690cfa16348d149f38aee2f321e6c3cd00da1a5436492af1016288c91c85f493872c1c64282a718050f364f989c30d420f324f9c9c30086476c7f4874c938718344e1942713e5270e53b89c307aa18349ee817715022b5e9fd8d2495031a14353881b0f06277484f900c93bb301461b49c380da18344a8cbed0ae62f3a4a5cd250aea2b5a443ca810aee2f3a42bcd3118fe2fcc5a187d71879211606a93c08faf0a9c49c46ed91b2215a037c9c90be501b646c806f0d3201b430cc5b1088a112c192c8ed0cf901b6037844700d90a261448295073909ee5b3857316c50856068939282f71474376406d80da05ec038c6a10ab101b62a9806f11b201b4222825b0d32221a036c69900de2364225844511da01b42e7867c80db23640378445089623b40bd938928660c941d886990baa1864036814104f652b408c851107e20fe4981884500e2035c10a933f031e23e435c84e8842b0ec403881410bf21f5c10a940a908b01bc34c85d500da09ec1d88619028252b4981844b11b21114476811902ee0f7c0bd83250a224e244a58b75286625449ba8c191962178c6528785054e20747b08f5f08fa21124a8c06f064a18640a0844511b2112c47685f91895221e47685d10cf91f5e6e883a08ed303ec1d044739a82221a036c3b111b219cc14f806d134901c6199807105450c963188324828b0fe40a243258d92236432f83250cc105ee2a48cad00de4e240bd894f16e905ee2a4817a87430a8c1c2829c82f71a6403788d9191e112c22288ed1c2e17442e789a5029205ec4ee92ad08e61ae41d089c3051e0a2c327cc1305d111ce64d806f191e05ec4ee88d9089611144768e170ba232844d28149023205dc34c8ca30b9e47141fb930305d20c5c1ef8c5b12a230620bdccad00de323c46c844b088a23b470b85d1193615346508511134a052408c81770d32328c19081050b46193c35884730b2a164ca3b86b90742270c13d828f0fae0a2c06b876901b24dd460c8ca71962329484f82a70f0a20740bd86a70c9a1a04696417b9eb23aa47918f691ece3dac17d81c9047a08e40bd4ca5994a0d92658c5730ada32343078cde88e71a642a391c508e60fe48cd80c5289e4eaa327cc9b00de) (q (ReplayFast.packedGroup 6 0x1b24a434527805a22ea1e3c07d078d0e3e1c789b482f301f40bc41118222149a0fec1c503f91f1e34587c690171a1441b400d83820032003c1c7000d03960728ffe873b45444b240258d0e0092131c26329b10c9e0388447073a0334354881b064e16e6a2089508b532f2428bc57317b50c9e014832700e20e742d486a1078a03345fc8517285608dc2dc45a9819a1f445a8844726aa2d5a1cec071088e16a401480cd0bae0e7495c8972873b42bc11b807100521a841e280cd0d5220943cb881b0f060c9c2dc839d168e32143a5c87918850e7606686a910321de4a16839d161116e61ed886126ea110c224849b117600c413c829e8b5300a42d480290bae1d2c4fc45a98fa2033495c4517819a2fe4a168aee88d32b7c9678b5a84df00fc3bc8345114e09ba1cec9f115de2cbc3fe8afa873316a42e243278052033403886a1078a084c78684471006033495c8ab480870ed48f38042819309f41938298805300a40648341877605fa182c2f105de0c9c16042fd819a1aa440d87df060a1464155858b0ea623d2155d3751c221cda0efc27d064e0a6a064c0290a2e03220a3c0d3155d0326014806b0d4203241eb8251133e051c2ac81df046b1d5c5bb88f483bf015c04d826d0899051e014806b04460c12064c02900d60f5c1288223018e49eca778870818f112422188fe8053051c12c8f070d6600a41dd836c8053051c8f481df028e096478386b319264f342d780cd133e111422582ab046a00a404380bd01920d040634235921208d401842ab828e16bc225844526be236448440c7933e111422581510062020c05e80c7239249eca778013041e21ec44c883f05fa22b20efc447028f11a41a5869d074a09fc15581df028e4abc2a98a2283bf0d2c1d2869d04fe0e641ce81df255e327c2fa8da309ce288ca068e4488b71a54957880b0b72116c5114469855611a41e883b510860cec8ed934b0e9b4abc1f988670cc512468ed854911d21d32234c49108d20aaa2f8c0bd018e085c441449188b60aaa234c8eb255e078c34a880b07f6288c2fa84912969116e3648a7911d6202c1fd85f5018652d4234913e855717c4021845b0be20aac707839b081a224a22dc5f1008617c4155881117c203341e686a3103620943ef87830f2e224422d8a6c912315d42b88577179d20462a685f1990e0d2c34e83a504fe0e641ce82ab150e0f640944389a9de2d242ac438186961a741d2827f073a052490f888485572244155838100e223641cd438185560d2c90f83a504fe1a541ce814911b222141b442ab949a0aaa172c25706d90aae64382e511220aac09583bb070249ec1c493df0be229fa1c4c887150653144ce4381a6ca27cc1c0823707124e6c9cb42ab82561a542eb86850556204454b8381046e0e244f34a698ae631e2408c0cd0d0a1a8c40d8783077620449ef8381069a0d3c11b8903249615a4056c0ad13b9204606686850d4620444a58389046e0db43588a85168215d453548118d0a1a8c40d878326aa0c0c38f93171a72066c53442ab98b6033434286a310361e0c15583d927ba02b460c42ab819a1a1435188250f2e20643bc88210dce206c3c18a8b158e24e498b83e11a72538c278807f05520aac20081bb063e2042643c2e5112201c2542c8250f2e0c6c6cd471f8d0a1a8c41086e70fae3eec27e8c3685cb153438f8695076a0f448b286cb05ca158419c842f01ee2a12628c88506d92a164218a85069e0ed4151826d11092f7e2a388f513871654809471f8d2a0c14a77826d14fe0f6428c94ef019a1aa440d87df0f061c7c70885cd046e23fc0249375036e23d4a2792988e3f1c7c4a8834329de0f6448493db17be277238fd4ef016e4364442871f0bf205dc9b28c110692270a608cc370ada30ba541ca8317e12fde0bb811897bf05dc4e1c3cf1a72270a096c349025a278494083e1153514ce09985331ec92a3e0669354912303344488de507b253bc2a48bdf0aa6110c22486a911fe206c40c8237110a1f7c3bc85cd11764d9468b870f1a052a161da91e091232244526c3d10c6e25ae36586b4918703344f98ab50d0a4d549b648918aa6293217ec13305f921c6066896b11862244a178870949b0c14246930c860b0334354881b0fbe27cc55a8a971c224dc49b78a4d060a30ea090c8a3133e0d3422481208e1f292463c87fd186d033654280cc83ef15cc5a740cd83ee0334304806d12a1033606685530e1d1cde68b8a9c8e1f2a140fb86030c121c3c39b89738e96215e2988a488e971a14353881910ae15cc6668cef16fe25dc4b9874a90af1a1435388191726268c4d38d251a061d2e1a290af23fa00fc137c11b04dd1cde2a480cc8e1f2a1434281f70c12033446c870f07b21a9c40d878317be1124221890911fe228c44293dd117627740bb85ad9a72316a181ca8f0aea30da058c3d5077e0824058426f8ef204cc7b2837b043a0c0c137874b0dae16b428f87368ea31a5433e41f7819a154c0fb42918d5e1ac417441f7852201b454980cd0a9207dc148868510ae1ba43a88bf700da1a1442b86a1078a42bc11b83450d4e20943cb88190ef20a44099837b04ce30442b98c65053607e49894c118d0a1a9c40c8779052231fc3fe8c3c83ef0a4434288570dd21d440fb8bf7949e2b662b98a32904734c42b98cfa83ef1a1435388190ef2) (ReplayFast.packedGroup 6 0x211c1ec93d5088a093c0bb81891a723062181c0cd016e087c0568753285e0d0418187d720162cf23a9c0cd0d0a02dc9aa88ff015a259c10f45798aee15bc2b98ac288d3039c032421f843e230c05b80ad08d24d5c34280cd0d4a20843f5881b0f06154c2228a7518ae49ec31e81771a721d143a98b5a88d3087c9ab821f0d0a02dc06686a510361e0c44c84690ae61f6210fc0b7118602b40ab88910d0a0334352881b104a1e5c3c1821f0aea15dc2b885791835087e06685c3043e2a22448c0b7019a230c2e180ad02ae065410f89530e8a02dc34280cd0d4a02b40ab85c3032a087c2a988210dce1fac4488c190c7649ec3a98c1b18462bcc3238fba91231a1406686a502ae170c0ca821f10421fac60c83db10c2154c31d8753112201ac60f47538ae630f40128c390d2a1d4a4a9c0cd015a055c05b88c30b86065410f895318311d1660b8573184d087e84486850d4a206c3b89011007e0d1440c87790f061f5c1f08d3912720de4087821f048a1d140934953819a422411b927b0a4e112c4a6c9a5298d2326152809c91870334a1788cf016e033405688c3285e232248cc0df091104de1f4813706f1232684486850d4a206c3b89011007e0d1441086e70f561e0c0ab8553025624646938ce3134e232427b937b090a122406f8c371eba34e248cc6850d4a206c3b89011211200fc41086e70f5615cc678897709fa4dec24286550912307406f81e9262d230e46180b7019a2264a1788ff93ba1f5c80648bb8b4e4102456c95304b219eca63425f84be08ac401c4450896242205bc0b7152d14962088f0681cb326c05640b7815a154c40180cd0d0a1a8c0728c4f18ba253422288210dce206c3c180cd0ade31c4293863d089605dc0188c0106920f3c15282a7160a0f6c31a80b7049a0ba463f831723d503960ab84450a4a316c93d852701ca215e127884681cb1114066863d02ee1a14351881b0f061dc4410827b0ae64ce45fe80e5213e2c0231ed4730ac9039637387ab058602dc63284fd0912195432c863d01c9200e06686850d46206c3ef80ad0aa6200c627943918f1200e066942f132d1d4e2d784450a4e19f4225899b006208b498445f183da21c2131d4ef088a098a05bc3db230502b605b89f3016e02b41e6855da7364dfa25ec2f9123102de05b84bd0aba200c98b81a28abb02b405b83cd26e912f605b845b98fa08d62b98c6283472a442ba8c3a825b30ec2b98c20816f02dc0668685025a1a8c41086e7034600a422d80ad0aba1524098c1290fd21f8489081310a8a12f427e8b1c816f02dc31a81a311a602b456682590896111447f412d816e068c014845b015a157412c94c70896111c7df881b0f0619ec1ab85f105fa26945458d39025a2fda0d1c45b015a033435083c5046a1a14351881b0ee2152428893570fd2084c0948f9320223c3427e84f703462aca2aeca9708b702dc482845b016e02b43a985af0d420f1406686850d46206c3c187710a464d7c1a194e9079a12e453a8c191f1e40441f08d39262e4a042ae8e4a8fb32d7c3eb8ae28ea7116c06686850d4620943cb881b0f061dc40ca80ad0a46152417e8c1914ea0d241f08d39262e4ce48089281080203a401f8e4b0ada1e8a38fc4fd0a89116e0568c5b079b1a5c293875711ea162c0a68752846b3efc40d87710d4202b405b83c508b618c49b082bb0506112c2a482fd18aa30646f08a74816f08d41e68fbf10361e0c3ef80b7005202b406685491c221c7c17e8c110fae0f847248b3c85fb1a5c65194831c4d02de42b8ab504a20f5c05680b70cf20bf21e6c685151e279a11ac235015a1f6445d80cd0d0a1a8c412879710361e0c42b812b079a1c7e4f792cf140d0f3606688ad15f2304438f8811079922b63eb83e1203e2cf23ecc0cd0d0a1a8c40d878310ae2da45838c790ada300c63987d9213d215e066942e846b033411a942f156908d6066942f10ae033405688ad117650bc11a81f90ae64c5c60e4235953a149c11a497389fa338a45dc5490159080e2ca8202915b02b406685490d0a1a8c09588ad2572317a456c81b0fbe50e4534430b86160a0a441c09901ad1c3e2868668864f054c90b80c103a637f2056c071088e02b41938bf10ae62f4a344ca8114f916e631c8931097a1952193c0ad064e0b8406685298d4616e440d40ad80e2111c056426f96be15cc5ad40ad815a09bc06692b913cd09be056832705c2033435188190ef232243878c6e815b22ec038832705c20334351881b0f061f7c35088830a521a2405683c504de054429382aa815b03341ec8e11015a4f72344c0cd1c2222b2294c883117601c419382e10d420f6c28c886112e60f144da826f819a1a8c40d87df1c22206413785ab119e1a242468eb90a523e224efc9f70ae627d24dac0cd0d46206c3ef8e11133b33342b98d0292cb2e242b98b7891070c9c17080cd0d4620643bc88830e1e25923a5c74b168d1c3e2438cef0ae61c3a4b9c3db16b1259651e8d0703f24c5c61548bb80e2111c46148ad965a4b3c614426f92fa294c1378b9c91331b243ff489382a2054c08a8184910734344418a5488eb111423a426fa15e09bc8fe48919846009460b48838ffa311a43dcc0d156121c655181f915a506664ef8b170331219e22a8f88907f1abca4342e381da0b8a021c3d1008520dea778b489023)))) (q (q (ReplayFast.packedGroup 6 0x93a216c18906be156434b8ca286bf53bc1ec8443163e22141b54131874a010c02686a1077604c493d819b0d2a16dc50e867d06be031c2ac8e270b1629ec37f419b809a204454b8ab505c21a9c2ad8613104a1e5c40c877910361e0c09489f3144a4c5c69c819b08592896a548a24902315243e54131809a0bac55a881102622a6a408c681049d04c609888451516293434440ab8d921a5c40880aa94a71b24055c0ab0d7929461a483e1250129361f0940e885b1a1498b834912720f8469c94e32502503c0dd810f030210b41564a3d940e300c6228c3727fe2be2512caf318364ffc5014a1d850e4b024fcc57318b1119e23389f903f22b5250cd0271ac527e650b8467154927c68ff862093df18bca4649e587ae04fa47fc717053914ee29d815b1a950f461e889e4912323fc4488d6292bf0f644af804900ad278e0a38b8293b3396432f49c5938a0da24dac04509324d3c03b499ba906190c2b2499784b241b2185c30b0b99051e99f93b9028e4a622abcfe10d66155a4a9c95300ad259e128895f869e255602b910f12a7416c0609012929734bc2b98cf892134414a5845fb8bf619e490848ad811210f453f43b58b7a0ed21dcc3b9029a330c0db44b5a94a0ba2185d24709690a7e151830b053d229e33b83b48e873ec44534589a4f60e8c628446388c6151a233c1ef03da32021e8ca5103e6285a1dcc1d312950ed63158620874700b41d14043876a0f44421890904ae010c2218954874712c4a59434d89360a8216fc4af0b110a1623385b72475010e1da804284c70b9c178862f29b9010e1a6804304c60a4c1e888ad12a5098e13183a30509098e1318285076a539a131c285076a098c1e883b506ce0b7c14283b507a20ee4104895287730d3c33c8843050a0ed41dc83d1108e16049ee948317bd124647a901285bf210c2488285076a0ee41e8836705ca113421c832b06720d3c16f891d00ad12461da94d9050b002c421828507a20ed44848257086e25521a6c3d106d90a161da874306560a14248834d04b21444411434d9fe60a7c1a68282850b210c1da83b907a20a14236c46d0a524d7c1a78c50850b210c3a183b507720f44294935f069e314400f8909050a257a484c3d123991d0e1da83b907a2010c1b6824912121d0a4a9c6cb085d24261e8836d04ae210c1b3826d121116061728580892312441dc494ba99205324a3c15f121d0e361c687f91c6e3c540d08e749233358c6e28d551af6351c6e08109000d243e78a847f1e2123fe69b815f2039230e3158668916f16dc9af48ada7c60db2453ccc9193213e465a48919b7235ca42bca25143213e450e484785ca022421c89548e870a8441887210e851fe63fc8a4f09ee28aa3a8c7511b1d0ee602183b90ab11d0e3a18424904715c409547f989ea13f451947d98c5e4ba23ebcfe10c511d4e3a985db0bba3e2a3a9cf3f0bb23d223a5c74b1b2217646cb438d93c627941c689d88ea33cfc23f8f428c4b188c3128089017d1d2e2ed8d8a8e87030c06882108e6700dc01a80028e3f371c6df86151b391b9614385f28ae330142b845a99f2a3e3430a8f60843b08743b692f68ae336b47c9847f1f110ee61dc91f48a5319ec1b3445ba42a33121bcc4f70ff10c0e27a8cfe85eb1a3c1de86ac84bf2694487424f97f6336c2b68ce4846b15e40d1c87b026f15d42b88cd6804b1c7c0128cca826304c42bb8a64826329842b88b1a825b0aa46ba41118d3204c2056ca23255d0136056804d17a60134056857317e1039611b82d0816f0c4c35f40ad809a02b406680b713e6157446c85530a9a149c222863d02ee215c2d486830d46206c3c1877113e604445e68b55177a2e948e7909f215a0a945768237113218d41ed8bf305d213dc07241118ae62d3c5db8ba3239e427c85682a515d208dc44c863507b6328417484fd01cb0c5c80740b7809a02b4066854d0b521a0c294404d816e4db408880e50099044605b87d1019a01342e1845b025a1a14352881b0ee24ce441287970f0621e409b404d846a013405b811112961a1406686a5104a1e5c40c877910361e0c563855b03460d241f08d391f72538c20183791eba066c0878a6b030221e439790a50e6504460888685046a033435288250f2e206c3c180b707b2093c12f8c42849f044412780ac84bf0f8469c937d0805093e34280cd128e1a92088c0ad02ae02dc02682350fa2033484486850d4a20943cb881b0f061d2c34280cd0d4a206c3c188190ef20d148159089007e229ca16823b116e2bec1f08d391f72538c37283791eba0bd415787f50eb2169408889aa826f1a1435288250f2e206c3c19089068a40ac01f83e11f721d0c200404d809a02dc9b6404d815a153411a80b7009a18d434280cd0d4a20943cb881b0f060f6c12f87d1211208dc975812c809b02b44b380ad0d0a0334352881b0fbe02dc0268cef26ea149c2a984870b8a44ec1aa8cf50b461d42026c685046a0334352881b0ee202dc3e89011211200fc1a28899015a20643bc88210f56055c41185730aa6341c4d8812b026e013427b892d12324dea11ac0b718fa02dc11a421f810e020c1774207840e53c2098c6c90d8102de056854d016e02b434280cd0d4a087c181824f11b2097c2a9844510421b9c2258909115a04c41a0c5af0ea1093e34280cd0d4a206c3c194ef04c6) (ReplayFast.packedGroup 6 0x3049d242578d623b3a128c5bd110a45aa124d0810559088e52384a51469080e114919080b3016480c86fe833710ec8874191846217da0bfc6cb07e653420bec68506921baa0aac4650509025e315916b0c4219dc0c840438202144a014c1550a96010c1018155012e0d2c1d2827f2692052c13582230052484c8f18381116e02f444b88bd128227341078e54812f025c2a68154812f055404b817d196e162c93d82030d3611b44cd854682fb025c0cd817f02aa00a456583d90f960b944aa409782aa05f42c582030d36158c124899b04a2151c2378097253109260aa817d0b16080c34d80430ac6266c2a3846f053e4a620bec15502fa09441eb899f05be53bc02b809b04a2080c13682b082fb0554101817d04b2095c14388f10a9211320bec02915960f644cf8057144a4f720aac20302aa1b1c17a415582aa09240be820324f60e6a0cdc20304b23c1c359836c82ab05f41af820324f60eec124855302fe066c1ec93df29b20e3429482e5121244ec74d8581120605542b181750b1e249413e85fa833705f4124835f02fe49ec1dd819b06cd09261af83890665066e0be835f0aae080a0bec519005205f47078aca831b5054018417d8a320d7c0bf817d07b24f7c172834f12a640520bec35f0a32154c0c6817d025600a402182030e0621142888fb1008d06360bf82030d2a010c4cb85b71cd2066c124818d260a1acc2c0451986be0e2416f417d840600a4035817d0777080c401896886bf0ccc39283330dbe010c1dd83d9074a14641af409784060e9434a862f12360bac8d58933095e12c404b472180920c12231c63914ad051634c8144877316440c58564832321040c84361936a0a72101c3610406539c9f883b8885b02f403b43b986c23794390846304ae09641b083d9040615343e593dd077210b44a947218e42154c231825906c2080c3909211069e095c1ec94ef27ba211c2c08909242e254c2b181750b1e4324411472186c2080c1c4446386c2080ca6c436989ee25ca0c8c6c903221dfa1b3c55313c509261b483670492095c35984630cfa18462de844c88c719dc74d83bd922a18821b0d3f1066505f64e68897128222f44c7817d13410b7e0148aca8407080c1d283610d2e0eec390858b0c2223d49938aba84071c841de862f11a60f5c1b083a50776010c23185190eae0b7c38b820288c70d8440887208407094431788d30d2e27bc4f28fb70566026404d829d04060ac423180408f97152474d43bd8c220f641b083a507760ef402189050a924f7428c8e9b085a28f21b5c6430d790d8630887210776010c1ec83a50a320dac1b0835f8bf20d7a1b5c61107b20dac392c34f06bd1c861de86df805233821afc3bb077a0d7c2ac46799c824a82320c4a51d7918962c787168c2300a41de935c8b931c8435f45898882197a286cd4d0902351a0c1d173030512ee89d90d90b8110f681d86be876b0fec35f433380524d720c1d09d0d8104866ad86c0805300a41eb82510306010c111804d0c5e04848d5869511a64b04a75841705d622b4997833321d2164437f8b750ac9060e014804304460134317812123561a544698251258253ac20b82eb087a025e04b828b13c9025e7bd82b1012e21fc2c886ff0e4a1592090c02902fe060c1dd8120871b1644a3741218052088c021804d0c5e0f5c46982510d420484451899f0cf219ec4f885190ab2151c65189c3289106468b186bc830700a42e4804300520944350818304460f5c1b5804d0c5e234c58f812b0cf627c41a783bb00120ed418b8297066646ec2ac87cb0a22084c0c88a19071a224425d917301a6372476e894712310ed601480430446013431783d704a20bc462489ee8307010c0148223009a094483640c78ff2215a014c0c7129e00a201cc0390305031e0148043132e0132034c0531cbd00a603480c7005204c63158e691155031e09880c7076a0d2c8f18699049223642c444ad8c4a021c05f861100610ed6034862b02620d2c34c8c9f0d9222bc3bf83f9076a092412b865f0dbe143474d43b58c8201a2098c043009a01a44af8249026202ac52988a70cee0ed425694db24b23ff406885970e61257e0348043009a1906063864106d1229e31586c9114e294c33286772916536a453ca530882229a442c6c9127612cc39880d31aa11b7e05f80311cf218822f4c0910dbe1c122c4c67d20022712034c589046e01a434c80c7242601b41a5867d0b46507c55a458980d2031c8f143a38b4a17a214fc6950b6e17cc0cdc5b70d2a3f1c02c8623094e4e52034c0c700d2066c1ec94d906ce0b944b3419b846a01a693d8043009a031c0cd83d914fe0d9c2de84b10cf21884357806920321afa0cdd27b0086013406383a30b12155c0cd855322763a6c2268045110a0a7a2c4ce270b1632dc4088b750dfd066e021804d018e066c2abd27b0d2a16dc33e834f0b1252cc58f85568337010c0cd40c780860e9402680c7026216b63158a530cee536c310862b0d92017432f948b005e1102098c8af0086207c2c8858f139e0172063c3a5008601341dd86a102620f64a7785ad0d2a16dc50e80c70cfa267c2ac913b12be162c02c8ffd0dfd16b609883d927ba05dc02183bb074a1464350842d0b5a152474d8a3d80ae289602489528b5b0b84353881b104a1e0c3cb8a25147a16b42ae4a25890e)) (q (ReplayFast.packedGroup 6 0x18bc354881b0ee21e0c19886cb07aa0ddc34283450ae60e6424390ad26aa08dc9ba8d2b0d2a05fc4bf826302ee069c091439990361f7c7088c3a86ef1f7c2b98e1117e10ceea0285e2834b0cec354881b069e171c36582df0b8606941b38637090e2c8434a8e1d0b6e464a0d2c33b0d52206c1a785c705be0e641a286850b860d9c31b86130d52206c2e388190ef21e0c36583d5034a0f7c1bb9497090e1fd48a241a58ae64e0441f8487167e4f7470e812f03490e962b98b42873315cc576434f8d52206c3ef82df06ce0d3c317836d9c221f421a7c2df06760d3c5be8b4f0b7e27d45c283670d5220643bc86cb16b629d4585883f02a62de43e683df073204cc34286cb07aa10ac0f286c30af6146c75786511d950d3e35483d705be20643bc900706ce16fc1b683490d0a29d42b98b0b107e27dc0a98b890f9a04cc1ef834f06f50e66509832a869f27dc1b3883f171204cc34286cb0d861afc2bd86950a6a22345ca433b867616842e182df07aa226444d884312ea1a8409583a5069e0cec1ea92af066e198ca2f80f5036d0d3e2ae86850d46206c3ef8a750b8e50e46ef8b4a86672b3441c42f5a1121a2216fc029023a08dc47d411d823a061455a429b8d92230a08ec29b023a01b416f8487259a325214dc11d00da0a6c16fd2b926d90a6e08e8487259a2b3a134c5b71365094612894da823b047440b829a823b0474026862b04d2236414d85ff1156325214dc9f30d0a047454b802926ae0134309942d0d4a206c40c87830ef2121c3d88d4e84d30474026862b00524d5c2b9857713e62a5c46c82690bfe22ac56742698d0a184ca1686a5103620643c18779151a538c24387a4825318ac330411d830a047455a4123a54e0f2a08ec6cb02520f4c08e805b01990476094833107a61b2c08e826902fe048c1df820d177e10bc1fa846f1c3a163c6ec4123825224d401481230d52206c3ef8771252638441994269823a048c2ba8487156d048e2b9811d825224d436582690bae135414d8ab3179a1a14961880b0d46048c08e9323103620645df87df0f061de41ef83992786306c2299144853704a449a857713e61a14949935515a109a609483d3126a1b2c26a826905360b7c5158ab305ea2f3214dc3bf05350b7e354881b10421fc4373834f00b64db2134c129126a18cc21d412985be033430482690251123e19d884315520cdca0842df89aa123c26a86a91036171c16f448f8ae6146214dc331091e0a8c14d8709172d146628c942d163914662ba942d14c113560149356891f0f4c198862f265d11be43a8b1288770cc41e992e918920ba2195c3390656210c06b43f7805236321afc68b0a6501d60148074866f1d34475432f8052449a182c0eb12f50b6693d857e826b159c09a42bda2760d52134c6cb06e601743158337065e0cfc32f89c707ea1cc42c885ac84af26c42b98980835353a473c418581664e240124145a4f626ca0a0c5930e2d009622386a101660e5c0128519028214440a283db10c223e4225844511da1a642378635032a0dbc158867d0b6a26941828105030a02640d485590082085c0a4864f11220c5c9318717018e131c7998dc51d923c5473a8f6f007e19d407182d904d106a61ed8185221206a41d8945b25ba17b20d4c6990a9a43b455683f70d7253c421d80d6828b009428c802901660ac4354881b0f061a64225846f18324dd453a83bb054e427c8a2817707be095c8874141804a1b243ff8519004a531c33d8631089602cc34c86a1230611bc64f82bd0d920ac446c894d028226d42ac84d511d2373c0a489cf035606a4009835e8283327c3648699076205048848673028a4a1c0d4940b138111be293927b08962694247402583461a849d3851d05621aa441086e70fd6206c3f88519034611bc9b68129004a154c3f4451d872e00a423b83dd23051466059869909d3454430c448f888a0c920d1c811034620442bc446fa6da0d3e1a78128804b00943f0446d8a3a26aa235c209085d1196225844504bd10eea19933f09d10f6600d8056872f46140594389a89654cc1cb40b3a0da013436782b100520e2483680b307b2112c02683d515921aa440d8783221e05dc21d857317a6427c574443b97e2427c57643d9969e0f5e2b98b5487130e2483686cf00990e26059906d009a0e241ea82b100521a1453a86a510364dd460c87830776427c0bb93dc877750049c04389816641b41c443a5879a15621c4c44b088e01341ea86a112120e241cdc54d07990e260588558870305fc34a8279143e4f3c06b848f06720a721b6c57316bd0d9e1ea896a86bf0d7c2b7889113d10d7e44889ea85eb047c96142e181f20bc216fca670aee2c7215dc4f7276e2dba141c117006104de1ef914481670b7c0598631279a1b4419d82bb088e4d841418361077e0a6a059c12905620b8435482df0d9641b415888210fd61b9c09b8ab910f602cc2238ab705ea0094553413790421b9c3f582df0d9641b415881370166111c17a936d0aea1fa40128ce485c30b7c365906d056215e405982f505c21a8c40d88210dce1fc49b6834f8b722b3a059c5af0d2a02cc33e8a7b022e35ac23543338fa22ae45e9888f14610bd6365948685cb086414c42dfa0da0132158d06d01990a160e5883484db16648ee82b901aa3b72101d0d9040509ae1fc8aaa84b3) (q (ReplayFast.packedGroup 6 0x1b84033800d01e638640808f43097e3d049dc80bd018a030c0398f3f00c23be44378f3b0dc21efc07e84f905360d3421840fd82023d0c37082e31e91018670c8d8f02023d0c26586e101b2079403088170e7a1efc07e8505105212fc770902d1e8103f6080859f1e8503ce37080ef01e2363c77c881721a204047a1807301e63cec37787af1e8e3d243a98390806700cc7a44073a31e003201cc4cf0e49003600681011e863d142ce8ef901ee03f4150400d9e8a003479f80731c3204047a184cd0dc203647a480391e7603f407c8ef91b1e08a47a084bf0a0a01843df42299e9200e479d80fd1df2070407c8d8f02023d0c26680c500c21f3c2c281258ab63b72030c6e10de6202c491403980f601540808f43099a1b8406c80c105f6194417183050f7e1ef477c86f30fb6018409280f70072072c79e8ee11b1e211474c89231e82044c0ab814d072a08a4481415d8ca63d1a039c0f301de0a8201ccd8f00723c62006c00d00e6386407980b480e73d1400680731b1e03e405ac8551e7501ce05a81011e86133437080d900e63cec07e8ef91cc6057c0d09095124501ce37080730f7e019e3798920801b04047a18f45099a1b840338e1901de03cc0788f3b108e363c0278ef902023d0c26686e101b21ef4006812502ae0574770853d1b55003602787bf0f7a1bcc006800100c901ce3708101108e3d0a033c1011e863d1426686e101b2031403d80671d3201440e587db0e221ef43ea8505097e3d047e9855b2a06160a033c1011e863d1426686e101b2031406180bd00e63be407b865d1b1e3cec01a80670df21f04423d5211e8d21166c7803502023d0c26686e11e3901ce0398523018a46fa039cf45038201ec0808f43099a1b8406c80730fb650243de855b0a0a12fc42340738dc2013c6c780730a7a255a370c1011e8603144228f470906363c07c80ef01ee46fc8c78f3b1c323be4291853d1e8a194c2ce81c11d320144370885585f63d22370c1011e86133403d80d90dc2502425f855b108f3f4c7a04845820221067a18f3f107f11f47a347019dc23a640b58700907305ac74c48359e7e208e2408f4682030404a5048179df2363c405c15f1cc5200e363868d198a458c35f48018d9253949a686608ff31b4485742cd859a21543b0478d80da50b21e4c3170f1a0f223fad00f0b3e4bc2386c5bf042d0e6e31783db05e23f1404d839a856308dc15845f18be22852011ce511cb6394c6ac8e5d0906008a0b8c1710425136635783db01324b8ca7842e9a11a178c11b878305d21e3c81440b9833a042403e805509b20bec386905701711fae2708162823319ec08c47e186de1f2e09986d988f650cc0ab8ec30db228347888e7302be36ea3d2c49723f101a603483b30d1a1b1c29d476d96ce2e6418d8ae280d300a4034874d970e15cc5cd453b845a1722034c287005200944678029090e2e7a001c53b000601a23a1c07f22d119d633a8743090211f46c247439e1e120c6c1473386720cc48cb8b14851b113c399828d05261d4c4668f308e6736bc2ec8dac8e4b19342834721801239ba381c20b01ad08be11790b08dcb16bc34786e48dff09540c246eb846e41b236fcc8b0ae63272368c23703091ae62db88e31fc24bca34dc185025510b67e991aa84c30064216424d84c209340184693820e3de2344c73300c919d64878d868ce719dc33d94af295918de92d8660873b18c436486370e62139432f86611dba16441ce463788724f4c398461980aa0204268907a8be321c40f785f118fd0dae34686c706d517ce2f98131019917ce09885890d3a17ca2fdc04b0e4117ce098858904fe17cc2d192b68b13048c02643738d9216241b94225844a0ae406180d50a2652d22c4c62b0b1116b636488af0c560dcc02e834f020213742d685fb29b619dc431877e8bf721cc2c8881e887f10fc23845ed819a1a9226bc0c301820fea076c0ed220e40d2008c71b0f3614ac26b80111f3916fe0ea81d7257d16064c88a368aff0acc177425984b2517a28dc1b70a3606d22bcd44f25f915de0619166861b0c3439445579cb636140ad8e888a530bdc2944547a3ea1562299cb0727ee2cf21c4c69907e20e246fd45298eda4b4a28ec11d26b90996015801b04c9065e0cb8ed7032e380c727451b83a21cb2217c69f085d14661a98dcc89ab1a643bf90190b3111be318936120da2dcc48191dc85930b247aa446b8d261ab43578f070b5e09fc8549457086e1042229c1ed158110ee2ba912a80a71a747698fc71265000e001805305963992217c353297d052e0a581d723dd091e1a88246885751449df4277a71e34ca118c35104ee08a41188dd287af4e4469a43cb9002377a181c7431a6a0c0c6644247848e37721d2c58f01ad0e6e15a8134810f021c04182ec8733026c1ec429985d24b7414c438180360624887434f8d92197a19dc7830675048e0148122826b50fc09a412382460d3c16f80cd0c5e0d9a1a7c123019a0b7c2f081230c121ba4304834f268a2a4a1a7c3a506c9069627386c282470d3c36582df034a0cc4091837706ce18bc16f86a910361dc435083990d0a0f2c1eb8487215a4d5446c823726ee33d41cd8527071a15642248443070200c21ebc6a910361f7c1e9ce1118410f2e9aa8ce687331f7c7088bd286ef0f541df846a824706941a782df06ce) (ReplayFast.packedGroup 6 0x398c003800f1c3207841148f3f02863d0c04880e10342067477c8ee10432363c3a886890dde023c74c801110263d12047c1130725003e7318007001a0364024809f032a023c6c78037001e11ec24b8f4301ce019437890430aa6049c08381091d3236ac770400f801a003c7a184dd0a25003e00691970092027c21c88150b86398c0478d8f006e065406c82291e7e0b0c044800708fe039c03286f120861d040938105001e09341228f18811f0124006809f232e0f6c24d808f102a1554035918304aa050c01283031e85036e0ca91ba81233d0c0708e630076001c0488d8f01b63d04917923481b702446c78f431cc600ec00381e104521d4406d40919e8603847318007001a126c10c808f1df205ac74c820f1e7e132c1088f4101e6078404840f380761e8a048c08901e63d0c070859d1e8a13940978ee1012213d427c843081230144731803b000e00340488e7b03fa0bcc0b18f3c842306f425f859f0e75083e10c8ef9001a023c0b58e99037a3d0c7318007231e083c7a282290b3a3d0425f873a81e73d0c0708e630076003410880f30a46086404781e11df205ac7a08e99097e49ac8d68090841f398c01d80070a6e14f47a28e990e2a083a079c2110c963d0c0708e63007603cc79f84951fc23d0425f84c901221c143e085090432463c77c859d1e8903ce7a182111cc6001c0068219011e3be40b58e99020e03cc7a084bf0a5903ce108800d011e05ac74c82191df2126c0228f43107e10e47a1800701e63d1422693d30c5a0d3a108cf431cc600ec0038d8f0422036e26180da845312347f042119e86363c2418f46841f398c00385230a7a4e7474c40d9801a465c56680070a9220542a691830a2a03620f0c523000e078423d848d0936125c79f8d8f1e863d1c49184cb0dde1e6c3a9845e83c3148c7318007001a08440f0927f0a7a3d1474c81cb28fa3f9437a8923041d084610881431e8508460068211041f083c6c7421184223cfc2658523000e398c01d80e100ca1bbc3cd845f0ea63d1a108c4eb001a1d44107c54d011d078623d927f1e8a424c23d84e31fc200347e9855b03c2144c7a141e18a46398c003800d099a14f474c828509fe167427a81e11df238640d391ba83c301ec7318007001a041c0e5879f28fa0bcc38e80170dfa36c477c41d58d9a22d20e3c5231d32122c79f849d0f850716006913f28be20ba0dcce6324d61c7437e84c11b61064e0ca81a1237a38620a1c4dd001a050a0aece99020e3e720a7c52b107105360e180070e361cac3ed905524660bcc1f5836f07f63cf206dc92301b645d2080cd8f000e43e201cc4cb0f7e18647a480390e860bec25f8f371e76498c70c40f381d6167400887390db503660638f4280e728b451a85ff145d00f68788922806b28ec51c8a3e800f001c7a1849701e63be40068157000e3d0c01a93e5042100d60798ef9000e3d0c06c8d8f1cc6056c74c81e1092e43241ea80f31df203646c78e6302b63a640e98035000e3d0c27084dd0ac6064c0da403581e63be401a8e63035a001c7a1800d007a363c01b84611e7e01cc289851109ba196c7a08f491e8e3cec2ec889480e7001c24b8f42807b001c7a181571b4100d60798ef902ae003410887091b1e03cc77c81d30069001e08080731e7e015400380f31df2055c0068211042606e40e881d703aa0ff47708f451e7a01f401e86e322160b0c25e8f3a807b03cc77c800d02ae040410881d3007a3a62080c0731e7e132c02a800709d603cc77c8157001a069c7318ee101b2363c3a8815b006e3a640e9821701fa03cc77c8157001a074c10b81c7038a3d1479e83f10c8503f61fe8d8f01ce01f407e840b08363cf479d82f92ac103f6024800d219a3c648cb920d05ba3cec54f8f3680e7001c0ab8073092a0102039c0731b1d024e43682a080e703cc77c8157086e398c0ad8e9903a614f4246918f02a636ac7f08db31e8a3b842b58f491e82157c7a3806d0906193465590230861001e0068157000e3a64047803c80cf086477c4007800e03cc77c806702ae03f40e981531e8e01b43a985f51296024c215400781e63be40338e631c32055c6d58ee1033a074c0a78105091a45247f08f45000e3d02033c53d1c32019c07e80f901c23cfc02a80f31df2074c0ab8e630076520c770819d029a041401580931e7a07148288f37061201ca033c0fd01e63be40ab80931c3203f408081951cc600ec217852301e63be40e981570ece0d440338f471e7e11f48dc8f41122a01146c7875306f90406731842f06de03cc77c81d302ae003410783fd08263cf43b388dd06a23b840ce83ef1e6e0c24160948b0c5e161a07ec0f31df2086415040f9899e3d22079c80b1b1e03660ab80b9801a023e24d804518aa0a4ca18407380f60ae41618f49011e0c1c3a44067822a14f41c94061837e06f479e838f1d3100d601a8e98807b363c01ac15b1cc5003601a80f71df203e479d80f31c3204047a180731e7e003406c80c5007a12fc7a084390ed63b840dd8e6301723d2201ec03501f23cec0798e1902023d0c0398f3f09961b8406c80611e3200f438287c102ba141a030c035093603e479d86e102023d0c09585d31e8e194c5dc8430806b03cc70c80731e7e363c03081011e86132c37080d9124200d437886f90dfa1f0404885750a0901860798d8f1c32))))) (q (q (q (ReplayFast.packedGroup 6 0x306c2888c3d09ee3b22073cba50aa2302c6138c3908aa18143e580e38aaa2812070cc270aa2302c0ab892b0c621b349a18445174a04cc3da8c3913b21154014844b26c22d7c01880e10ede223c546933118364d0c366863123a21ad461d852707b630b499f83270c8103866138ba502661a2c3bc900706be14d41ef857b257d03762a88c0a8173154467040b5823e2b5201ac5530aa204e42a980b5006a2b6405c40db846e047205ac4470aa602d429880b881b300a444c89df0b8e27a205ac0b90aa617cc05a40b9806a154c5278447149202e42ff85f3149502e62a98549146e111c5248fc110361f7c6a49322806b154c01a84471492024e2439322806b15242a88553012602e42238029006a206c3b893bb13be42b4a158a06806b1aa47e08034817308dc05c8553030a14c205cc553012602d62438bc6815315cc50140938126027e24694ea812715242a993a10ae61a0c2238553019a1a8c40d87df145a3844518409191320472047c38302a1019e6c181591add019622a87e080c7088c52b40618c5618dc2cc40558752048201cc17f0071013e54787d0807b46fc3f640398b5e18b42cc92590ba900ce3178620802f1ff494192ce8023520c6ad8564801f3d3c7d685e51f4500367a885dd1f49001e003848d0065001e0198437001a148c23884e71e8a122c7a180391b1e004477c800f1e82001c00b81691b563b842b5855f1e8e120c50d40178066139c7a280391b1e148c2458f4301ce3d242638e63006e003c7a08081000e3a640e580171e760bec86540178066139c7a28e99039600e46c780e71e92034c06a804f00223be40078f410102398c00380170dde1bcc38d84ef0d263cf41b79254802f00e46c780e71cc600dc0038062801b00cc0088ef9001a11847a1400d9e8e00e46c7803309061b7c006853d1d31003600380391b1e3d1c2418e63006e039c03286ef0e361bcc27588d90066004477c800d28fa209c0e58ee11e8a139c04780168067004477c803300aa00f40b28498807b363c41a8e63006e00f40078f411e7e001c9904055807a3cfc0078f411cc6001c7a1884110661e2437c80391b1e00dc234403d8a46004477c803303a605a40a980111df200341c48216806700cc01cc01100cd00ce74c8f3f001e3d0473180071b1e00dc019803d007220ca01ec8351b1d00ce6c780331d323cfc291852b1e8a208c7318037001e3d0479f843309a2001c01e8f4301ce019437786f90f361e643e08ff50952141c31c8f48807b004477c8f3f001e3d047ee855b1e8e21243d990790ea63fd201cc7a10f123f9437c80a928f900ce74c80331e863cfc0088ef900aa386401c800f1e82001c24b81c5104600f202ace9900663d0c0088ef9237a06b410c84970fee1442019c00f1e82004477c800d097e3864024882d232e20ac0ca8ee10066039c01cc2191b1d00ce0e18f3f001e3d0401990650c323d2417d83011e760b5c79b4033838613ac7318107001e3d0479f84d100aa004477c8081000e3e747a281d70432363c3a8803700ca03f40a686ee8023398c003800d006607040088f43012203ac2ce8e19237606540ff873d20ca018479f803902b9018601981c100223d0c2ce800701d6024470c800d237606540ff873d20ca012482d80610af607940078e63086e11342b1828111aa3a64935852300d650ca01cc0610022024470c8f3f00721d440b580408073003c7a084330de641e40088f4301d6398c0038161007251a46c7406188f600440488e1900663d0c2ce80eb0382001c006849b02021cf406d81fe80bf049c76d8414807300cc0a780b88023017c74c803300720184008847b001e3d040dc8e19286a144419a80b480c300cc02f8e990072398c083801108f6003c7a084d303820204003879f21ca037479d8e19286a0cd428840398a4614ac01c405f802254446c78f4709023cfc29e848a8073122c79f40118072018477080850022076402f95111b1d017e0078f410066134c0e08e63000e0034027803701c6019437786f50f361e6409e873f05e607fc06b84df1e923cfc21988331fea15f431f84aa802300cc73180071d32024c6c7803701c60194377871b0022017a049c4970932071c2a686de80c300cc0078f411cc6001c084855f0c8a10546c7872f093241940b58e991f3a017e9358f3f0a46122a01cc1931cc500ce7a2918f1e7e00cc01c883f1e8500e60708f4480673d1404f800d28be001c7318f450072363c01b80e300ca1bcc8c78f3f01223864024805f1d3206f4019405f9e8a024470c80490106027c04986df231e3cfc0078f4109a210cc0038e630072363c01b80e300ca1bbc3cd845d0d0e1bcc02a8081006606ec03081bf1dc23cf40899217072a3d2486c85df0062086c369810b021a1f242974033801e3d042688055010200cc79d8f490e86498c79b403981c2024470c8f4301d60364022805f001e3d048c78f3f0866134402a80811e9203b479d828d1e8e3fd483c803881db0bec32880ec8123398c0d0809081c30034270809f0a2503660dd81bd0e01024e8c78f3f001e3d0473185230a7220cc0498e98813f11ec0078f41231e3cfc21984d11cc6001c24b849b1e86363c7a380eb006e0194377879b0ea61172049cfe724d5023e0688f431b1e039c027800d01263cf40e482a101f221cc17f8f36801f) (ReplayFast.packedGroup 6 0x5a61ed839882cb18041e5414d81a60532047c115011d03fe07f945e82c7070c83b41618b860c2a0aec5fd2881054e2f783f682a316c4308414f8c0a3eba0a6c0d5084d050e03686a8827b15cc06e406180c241b2090c0691736013c090809c8203013c04e8101173604860908123172609541cb410182021f4404e839f009d04060808121a30a013a080c04f013a04045c98121173601ac3ce88c91729048604e81011726013c198879d04aa0eba080c04f02462e6c034c68d00d1022e2888ec880d335fc027c069172a0274035804f027a2e645c98121009e01a45ca86950d8e2e4c9ec89df0d5a022c3e885a7020204f45cc8b7d0aa22dbc15d851106f23a6c73a81830217056c76441018daa013e0348b9501161f4409e8b99013a2e6c066804d009e042a045d357013a01a45ca810b013a18bc7e5814301161b1c5be8b6f027a2e6430582bb013a0f6c5cd8101201e19ac18b88f32495022e5be814316de04f45cc860b057602743178069172a022c0a68b9b23561aa424f881b0f7213120a6c09d0c5e1b1c7e541438aa22d9c04e88e10c5e01a45ca8b9b0cae46ac15280dd12722d5453a8449096209a2085c06b172501a6085809d00d22e6c30180cd06e22e62034c10b23ea1b1c2eb809d27f201a40a1814d173218142238b6e829b095431a83350f4a0d820a1cb930c02501a085c10b173204f623b809c8217042c5c9813d17361b1c04e88f926ad042e0858b6f013a16945be8ddf122e1f8c31c935710421f441ed805b0d8e386c5cd413d8dfe0272085c5511736121c2238b92813b02745cd94070286005e085809d17361a343638809027a2e545c4845513be005c5cc86050fc22d520a1c09d0aaa2e6a00bc09d173621ac00b413d802e02745cd886b013a2e6c00b872907be1b1c70e85b70d1e244c36a92f327b22d9c3b68b55089e14dc4ef8b89026610043e38790807b1a3c3168417007904de34793868243182ca034109876611aa00bc10b171202745cd810912262d9c3e88ae327f21b544ef8b55002e0372085c09d0a962e6a084c09d17362e5409086911afe2d9c36a810917321f4431c85ab15c62d5408580dc82432e5404e8b9b02122e645c4812107660f0c5aa89df02660414a034121813a47d45cd410982120372085c543074d04263e8809d17362b8c9a18b5525564fe45b389df002e152c5c4409da6ae04245ca809d090e2e4a04ec109172a1a04571809d0c5a06141b3823716ce042c5cc860302271a9440d875f014302847d9410b888e08942cc409d82122e543408ae30fa2033435280dd104a0a9c3cb809d173253543188b6710020132084c1091726042c2c488e110a604245c9810b02462d9c5be85890c262d543428ae30bae236c46f8b990eda1824a0788590f6e0f9c1f484ed09f6534a085d2cd021604242f98b9282172e6403681091726013c3e84109821218b432b82a502162e645719357030a111c1b38237275a044a084c10b17322b8c3e880cd021203741538185046e4614089cb671f664be43b04109a6ae1a540c281090a4e092c1aa8340821723844ca410995c6037402683d50b122e4c3e882a702122e5404e9183173104265c58ae301ba16245c980cd0fa20a9c0c294851ec60a1c8548ff728463db2082c60508aa1b62027cb7d009e1b5431c8b950b4e184c4708b9b26ae040453a8527089221440c6410196de4b5c6fa404f8b4e245c5b781011736013c34185491711013e309804e8203169c48b940681fb16648ee82a5026e0e7207cd4e9109903b6473948881bb03e461e802916be0384a238ba501ba24ac07e8447186e03b461f860902460b7c9a28c1b15ee4bec2b784870c5e0f6c02d8553046e30b461c83c50d2a077c20b84d9071a035a07ec0dd020230dc05980fc8203038406e858901fb154461f40b381c22e940148b5f0d0a0334352881b0ee24cc405940f981da30fc07c80fd186d03e622380dc81c3038461f80ed8aa20372070cc1b01ba353c2b78c2d05b2111c6c48c3881bb037461f80e301c22e9401487f916bd0386071938901ba30fc03680e3181630e40708c2708ea11547c480e787621562070c0e31872038461e80dd187e01b434086a310361dc4012823700522d7c1ae8c1b0c6211149b0844b08de1534502856f023e30b44948a8c81c3037461f806d0d02038c6058c1b030a13dc12a885915ee461418d8c0081bb038c605892b01c2039c1d9846b0a9611d461c80dd10ce309a073c0e101c630f46058ba501ce1a3c489855500d630045028af71836144418d84f70a96309c8fa813306d63ab4145938681cf038461e854b01cd038607080e381f230fc07183b30aaa152c2a340e381f230fc0148b5f186e03b407140f9981630dc01480f91a9e306c5af8c370c1a50b42438af718721aa440d88990fbe30f42e2943909ee19ac61d892d089e09d207ec4870be630e2071c555140a038c06e85510a9603f2071c0e301c230dc61c854b0aa2302c30080fd984e30e45d28c0b08aa1f2a070c54b01c2038a06ecc39187a360430280dd187d03e62e18589090e30e4079c6950b6e19f474d82bc81db2e948fa8551181603cc0768237143a21dc61d40f388f61a3c3058c3d0a96244c95788eb094e288a076c555122611ec5028ba518020dac2a58c27005204cc5af8e95071608fc5468af71132)) (q (ReplayFast.packedGroup 6 0x48c03982df0d42154c0ce883704f616242a493a310321de404f8baf175a282c1a2848702660dec5b88c60813f048c2a48073012727e463540738a92024c3a2809300e6152428b807307c215cc04980730a92162416f812301de1a84595862f0aa606742438d050ade17cc6808d090c12195c1c689ad1f01024e03980d90ae6027c0a08553012505060998a50813f1624243809f17dd036609e8073890e152403980d919962f2460b855307c2392451340d980e6162430980ef0d061a9440d88190f061de406c8ae90f622bca06cc2df00e6152409186a107b6154c0ce889301b22e8c5b68a0281b31a8409185890aa6067406c802901de050403986830d4a20643bc881b0f06184c3d88bcd169e50ac3fa8237062e126c15140d980e61a0c352881b05be17cc60f8bd119ca154c20280d88283308c5ea8ce90aa6051a039c5490b861a843048553028201cc2f98c2317aa33a40a3c405146501ce60f8bd119ca10140394141999e17cc66940f987360acc04c8591074903be07c814101de50b406682c300da16b43048573268a2f520a0c0f900520b0c0a080cd0c1216b4374414181de00a43548821104a1b9c3cb85730282507437485f3090e2e020a0c0f9005209ea07cd185024503be014812101de1e3409140ef80520484077942d00da18249a28bf281df0b0c07785ad009903be014878d0241033e0e4812080af01346704049843201dc07781b6804f0774693401b8cf2155a00cc549159a015c317801b0a9a0d9c013851b00320b5c0a88622804f2b3400d854d00ae18bc1b38697004e4e7ca248bc50d89009e566801b0a9a015c317836724ee008c06786970052152400c81511d2e4c7c08b8355049a0ad47e2401b80ae012445b801b0046033c566802721ba16dc121803103a6045c71380f90c5e10b207cc62f235624ec96540498a9a20445668057004e437400d802301f20ccc067854b0c5e1524024931f028200c408a89f12596164c25986208283090c02b40278046015c07c83330a9600a42a4814704861534024931f004e0d52024c5b100120502013c02700ae18bc2a4931f13e2045402492ca828f0c5c00d80f90046015c067854b0c5e152456686571cd222dc2db8243054a0b5416b803103a6045c2a6819d042608446ae88650152275472689d2828306741098f0d05be083a00dc057004600a400e801b06aa22dc0d140f9a526015a067c02901f1018e2a682fc80af152c0118063009a1b2ca4382350046018c026854d079a015a043c9a90ae625e2031c02326ba15341e68ce080af1b3c34b80290a92008c0b48e96809316540a0402580520d52011c549009200940118057019e1a7c1014049804a094c02b921f00461132012c54d0a920124012827f0756350a024c057004a487c011844d00922b342a5869f0a3a06dc0da92ef03a21cb413140258046015c067869f0976385a011cacd0c6a095410f81e1159a18d402b8e17088e153412a821f010e16d439a85c30a96033c161822b004a112c23282110a3205dc1d5814707be0e14a3d81db074212d4239872d031214441818321004619e44ef8a1705d202a2011c0231d123614789815b00c5051e56680570c6a385c223854d04aa112c10880cf0ce6193a043c4470896015c39a8e170b662b3431a8255043e097c0a4854d0422152c0678087066a00944a583030a22059c7ca846314b1021e31a82550531015e49a808706a20d4c48a867b0d3e051c043835106a6052c0418031086e153456680570eae514c081944880af021c1a88353122a124402b828082972b340438057036e0d441a989150cf61a7c0a3c58d0469021e02b835306a2033c566844b0096112402483290a9614440db8147023a1504181819726b5015e1a880cf0d3e2b3402b854d009601242fd86af0bee376c17386bf08261cb202bd1850a9a4bbc04380570d3e1af202bd1850a9a084c566944f06a6075c434858b00ad021e3578acd029623b404384230445052e3578feb0a9a084c35780cf159a10dc10d814b1056085c39680c303bd088e430840c819f033c1a9869f0446006411282450a6e159493086c4848b088c00c8234844b088c00c82350446006434f89e11161006600c862f159a3f2c04d83d9009613640b587648447033c1a983510cf618bc1de421ba892514c9cf421180820b8403b40cf819e152470b804b02a1033e2a48e170b7a16c4226854d019e385c45b8acd0c5e087c2a585490092016c0b582f1152a187c10d8acd09b224741ec40cf8a9a00a445b8e170b62152c2a480cf042205241d583310fb247b402083a0842314640bb81490d3e08dca5e828907560f7ca7080090e423ae46d6815b0422277a067ce170b7a2b34067833121ba2822067c62f0d3e2b3410f80cf00921f6210dc213023a083c2d88335001214441818f1484234234054420f88ce0f42059c04f215a02ca0ffc6c903fb18c433041e1829211920efc9bb05d9023e047867c83b31f3419d877a83a704549af41cb98260b9a0e4d0b101b9071e40a8568838b18244a541c38b7e2a620e0c6cd0c664caa0dfc1bf0aa2152c5de86010c162fbc5f986b917e2511c48341bf8b9a1f9c3bb81b9a15a03720d6c5730241068629383dc833b00a41e241938cda01b4352418d8d0a060e802881d26720ac435240a9815203720b5c62f0afd) (q (ReplayFast.packedGroup 6 0xa6a06cc07301da50b4a158237023a226406c407380da01ca076c02914e902be0e78c8c813f2e4459c942d1a35023e9c58d148023004403f86ff00fe01f4095860900e61aa440d84870fbe093c96682aa80ff01fc05c8caa8023004403f808f013e03b40578b3b1a3a30d463b823f068e0c6c2a782cd24ca2fac69092cd129503b603f808f013e02bc076915b00f903b659980ed090e0bac59a40ed8c12036659b8b1b0ae606cc9aa40af815e061405c40af846e02bc59d8c3518ee0c6c16680d91a4102be11b80ed015e2bd2076c0ed01b22ffc18d80cd0fea0372076c237015f42b43bb8825049602bc354409f80fe023c655812b161e3134604831b013e08dc2a782cd177632a403680a782261fd40d9409f80fe1a6c6554011811e01fc04f8cab1812213c1a3812b0d960f546468185046e0d643bb8573104a1ad40d98010813f027c05380b901cb06141ea86cb2511029e05380b881b3092c13640a7813e061411b824b014e02be13680cc814f461417a409f80fa46140918beb068a2cec11f86cb267649943b7894b21161a5404f8d2101da30d204fd2c129d63f1c0aa408f805206b45bd407f8aa232342a881ce80fb343c2b98cd880f713f40fc90ee80f30b1c1658f1e80d305b403486ab033901d61c18115222501a60b6808e80c3126c2ac400b9b2a36ec2f28dca80131b240304001800201e440d81430002002c00488f700f2206c34286a50f1e01a403a840107be01ec49e86c911d601844be9335125d01ee000800b001223dc03c881b0d0a1a9403483fd0c12180c497897d00d60a7a03ac0690016000418b805d127a0c6c304889d0bce24ba004c07910361dec0348001001601fc03d868529c639343528267062e0024014805d258223bc301897c801301fc000800b00f601f497682371f721e140c6807910361a143528e4d062e1deca71826700d20ff4350805d258201d4004407b800201f403f802911824bb411b8025030a244203cc02900f21e0c034800b00fa01fc4638d39079e23041a1869900f602bc040c5b10cf901ee03e807f0f06002c69c83cf0ce201e4460800100da389203cc78300f101a612b8069000203348e392f90fe501a6034897d014e206c3f887830052020403f80d90b561872034c0a710361e0c014800100160ff4026809f243a0004053881b0f0600a4066807d00fe0d0c04f8185046e4bec1e788c6802318b42f6400b805223440008069028e048c005807b01ca051c00086ff00221a140a5893d236a060c3c2414b801601a400086a5019a180c01c897c8023000403e807f002223da0a3d18500d103960349185001601a4000812312c201ee7df8910801701a40058001024601ec4d3857312ed01ee00086ff00f622a42b988b280f701ec01480e480f7206c3af807f00f60b4411b8783236a00040918185125d0396000812310361d7c03d807f11ca03940c28000801701a440d8783001601e68da80788017002c46840d98fa246d449b40af8052027e94b88e480d301a404f401180220612034c81b0f0600a403440a780020334354409f80023efc354806d11f901a646591b5123d00060008575253a000600080af1115004611b92ec800301a4008800080f303742b9892680033314394800100f2027c2c584b6813f029c04f800101b201e40f193b50d1a165c4a2807d00fe19f40a3837f1dc9051e03f807d1dde129c76f88c512fa276c2f28ee880f3000404f80a701b201fc03e8eef03c6235c9da868d00f2152c2cb84b1028e188c33e86b327b6416c47684d6828f01f403f85b712fa276c77485d91dd9036634690190e51029e000854b025e3312000c68d013e06540538001010201fc06c8729029606ac0d3854b0aaa1adc80c94351d4e399c0a38efc82971ca404f868d00fa020403f90191dd5051e7b5859f0f450366394807b010201fc71083c7241e0ecc717409f813e0f6c2a5868d0d8e016c0c888d706c604bc35e409f87b6027c36380d900b625fa06cc6c7013e0f6c03e808100fe3f2c02d82dd096e3baa04fc6c7034e0f6c3e988f90d6a0b742a888150a22020403f8efd1ed6167c4b789b709ee2572008c09f002226642b7896e815f15d42b9888080d301a44de40118022027e95580698ae62632008c9bd253e1a3401480690d960f548c286b51216152c2aa85511326004442d895d0266027c45980af0c5a226c4d381cd136e14444b7823f09ee3a4a057c07f057e0f04752409f8aa22574040862f0fa614444b789b709ee21747634025813e15cc2e180730246162406c82df00320f6c095860d090e18bc9cb80dd0d4a206c41287df0f061e5c0578237004a31ec9758bee804b170c03980d9003244ec74d812b0c1a4e5c352881b0fbe37d42d18695004a19f206cc0ef0246162403986130b8603645828aed16221a1430686a5090e206c40c87830ef21ec407140d98ae6027e07781230b12184c04f8ae9163a0d9434286a5103620643c187790d0a2c04579893929c634e498b8a51055a06ec087875b20ae10ea04fc2df0b120f6c43086a1003201cc04f809b02d2012c0b581b70ab22494257858f0ac5027e16f80730b8616241ed886122763a6c3178915017e1882039c09f024615240398baf0b120b7c35093a310321de42a9819d106e09ec06c857317662844a23848702660dec5b88c7a81b3) (ReplayFast.packedGroup 6 0x4ab439180fb02561acc9c184310c5a0c6c31d81239bfe20f2085d2ab01f5022e045812081f704ac64880fb0286206c3b8810b030a378431d410b8052315a07dc0fb017a324207dc12b192200a407d812302160024218410b8286206c3af816b030a08dc050810a824703ec2d881231922050c40d87710d32061411b8359068619f2091cc9100521bfc56e410ba30a2d8207dc0090eaa10c46488185046e00a48578b6b020103e614a85d481cb04848a280dc81b72be4622831b180502fe1ed8fc501f204fa05ec021009902d605a8120801f042c6e2400d801a003a010c021046a03948c2812300421cda030c14310361dc406d90ac80b742b48578ba68043008407d918502462ad2010c0fb0d960f5402d802127da02f40aa85910b1e0cac35085a10b161562010c15524f616442c7832b0d96018401094f112b5018605e815500b61a84365858f07aa49ec105895b13961644195858b017e25fc0d38061039502fe2c8858f01ae0a1c18a82db0d6902f636580958e660dda02dc3d5012a1b2c02d409582aa163c04a83d50b22162c07d86cb0ac202f4104927b01ae212c35f8677017e04bc9ee40bf8d4200a4314830f056e2564030829c817b0f5401084291076212a04ac15507aa162c36580bd0186082c19c802106ce1aec31781970ad206248348629017e02540db4197825e06c20aac0291bf6048c07d819702aa06ac0d9820b0182159c1ea86cb1c3a29dc425802107be27742b281770d4e206c3c1833b034506ce0d585670d96256c36141ab895e158a0cbc5cb036606ac07d8dfb02460334985867f0d2a1a8c40d87f10f061b2c2b194e1093e065c2f183df14264a620d9cdfb024603ec0d6c029119d06ae07d86cb02aa312c07d8dfb02464abc53b80fb1bf615940bb80290246033436586c307be1a8c4ee881b0f06178c0d1cec516ad05566fd8123156a03ee07d86a10d96068a07dc6cb030a174c2e884452522154c36780fb24f60efc20883b9035600e48c2862115420554257884b0542086421241ab846e033428880290d523e4c40d818d01f9068e223825c832f311462089311885064e1d6804280171d2c005418d8ee242b49ab400d801a176c2ec8f4a83171b2433086bf148a1af20c1c1b9024104462c8811082eb2264021414d8492199a09bc28f026d0196291806480af21e499c404383fe111c02b8631029a1b24021865e829b1b246038ee680af05d407d814d0d1a1a6402b414d8cee18c422286c90baa05d407d802924f61ad40d0841081f71b2407d8677029a18c42ea82930cc1053607d86990d2e1a3434a844703d60efc2ac40fb8c620d9c36480fb290e08d207dc1750c620d9c22286c9108603ec35a863d0ff6060c2a0818b10be198207dc18d07ea0fc40688843132a18c40a686c9067e19a407d83f1080e07aa0a6c6c901ae053432f418d8d92111c360825904e5060e3648631265a10241ce417592c2477421c84d506e616648ee839d241e0c448b1856481a3034406a83f327c105b65b18a8515bd05ae0c28169846e05a43b080a10d3216c48a8825b064a46142d8862d0c4212c462d4169a00a20740c9835882cb01b49f3415584963ff42cc40df822a203a000c00101bd054600090ca8297000482740bb800202ea0a3c0010db9045600086d6820b000436941038002430a00ac001002903f632380dc81db33f459382a7184902be6ae817502710246011855881174edca214073a6d62e3a00bc54b00e6005c955832d2686022c95f80fd07f5022e008847b00e64aac00b80ad08b61a340459023052e0cf49fc88890e1a262c33a80af08f6170c74d91970122040c0d740ad83aa0a2c95783b70159005e045802901da00449fc8b7b0ae6005a076c011028e180408a808b00e64fe49a180ed047e152c08240ed811600440a3860100e621ac9a180ed166e21dc57540ed8022051c3008073268616940768bcb0ae606fa0a3c11500522e3c0398147022a4d0c5f34115822a052c0394147822a01cc1a2814702974abc331854b1485051e039886b0116347ca148b34822b03f4394410593d62bac0328b2881fb078c66240ed847e227c99c40d986464aba057c0af03de07b463840af941e07cc52040ad8d1a02b2048cabf158a2b0c0b28ab0811701cc0e0801108f64f9400c86c70d1a290c35e40738aaa01cc03fca410ae628a2039c0ed23ea0f042a583b300e6023c008860b0d8e1a340458d0118d22f641a2807f02b61afc1ef835a811700441d9808f0c1601fc099855c80ff00440ab86c70d1a015423d8201011501ce1d98157011e0044305847b078201cc02081c3052a0a5c147854b0a1601fc04880af02662f8c0fc8bb0815f3a5474f8df31d5e08742eb810481233a2c7068ef71df63c0c099852880ff152c008847b1a0231a427e81f90a223c52039c3c102ae0044047860b08f6152c2858d7300fe04cc680807318d101fe0ab847b17c62ec4039c4fd03f237142bc8d868023004403f808f00e60244a6a823481234614091807c80e7023c057802914ea30640398091046e061403e409180e642b43b787772116209404881b31a1e1a9407e80cc812342b43b7908b00e60d1c04880fd1a2d024606692fa80e7316c039802901b22d74a16942b15ea08dc04840d981da0d1c0128699193e0364457877f04a20f7c28782a50792)))) (q (q (ReplayFast.packedGroup 6 0x1c9c034407199aa30945eb81d9170d01a667985731a510196011899d0c261a64014802300ca2dfc6798ce3183a03340a180210d06206c62f80a31a2e1fd43c18237062e25fc0bb91cf0bc60a941ef82910d7d019630980290ae603840808d29068e03340a180210d0640ac40d882118f2028c09587370f061fc43d586e7025a00fc2dc897f1a4605dc16c85e301f615641f2836909e24dec0ab8489063e0542031c56f0021007e3468029268210fa00ec01d003e170201dc065007608dc01488fa807700ec038844500c6144405e915100ca08dc01480fb089601ec018806902e605bc03e8f930116375407e407d846e183c3748255220a06bc85781890ab901a601d8065017a01c4225807b00fa018c288854d046e00a407d807f00d2183c37490af152501fe2d880fb15420954143827d24b21f5c2b8407da4b61662034d151088a00c42a685b1046e095405882a100d21aa440d8771030615b40088189070217e4a5b86b1068615cc1ac816d0dd101ee01d8971017901c60108071007602f403286a1033a166492d92591f8e030ca1840718dfe00ea032c1850075018e01d86ff008600ee012803a80a32c84a168b8080770084026802900a231e40328c6d007603cc0314065804201445da868501f631e401486a710421eac02680f31906181c7da8c5e80a3254401086a1009a184c07d81230d0a065403289dd07c201c4353893914a24c5c40d8819104a01440de87830ef21e5c76294e30802043c17b8221055a03a43ac875b0e8e419482b81630ab2055c09d80bb08a205ea038c0190a9a14cc91e40658d0a0084091804d01f601c42a686a7103620843c187ab00ca04c404b881500f630a406e8c410c0e3ed460e407b87c24c5c9e48ec480cb1a1401080290d4e20943cb881b0f061dc407d807b07c221e403289d70dd101ee07d82c301fa036c9bd8c4480e31a1401486a7103620943c1879700e2277c8578879015101c634280210d4e013407d8071058602ac41086e700f6338c69384f727a101ee41287970ae64ffc678404b80960cba039c123110d019630793c4807715b4008c03b0022316a01dd2ab0075017e222844b11d9004600885550075005e30280fa802300440398017163600ec36388f9032d005e008803b00e61b1c0cb857311f22cc2008c07f0076005c02f801100ca2f940d0831b24562f9c302807b17c5019603280738076005c03e406580fe00ec0c9808f063648ac008803b0a9601cc0328d11080a30c2032c60500c901ce64b8d010c0a01ea02fc6d50077065c01d81750e6e017c0088ce10d02181c352881b0fbe377a02fc1970076338444c80290022017c30685f3166a50b45c7405f80be065c01d8ce1113205d401481a7171a31cc5f28b331a32050c475881b104a0f7c3b887830f2e1004a4a8c2e80bf00ec0cb8ce102ea069c1b7804d115e017c03988531a3101ce02f81970076338444c8029002218342f9807321122e3a02fcce106de00443038025032e00ec67081a70d0a22640ba8029032a2e346398b33185e0d1c84483e102fa40ac11e905d23a60564083805e8077338401d86ff0142027c66e85731a25027e39b8ce1034e0284026814310361f7c0668e108077028404f80a70076044c59b8ce1034e01340a1881b0fbe03347088b32822733840d3804d028620943cb88210dce03348ad8c73283a343a01dc0a706ae027c0508ce1034e01340a1881b0ee2044c008803b02aa42b457a403b832e33840d3804d0286206c3b890ad10421b9c06681950cb2059427b850115ea1dc43af82d306ba00ec2f44155863606aa089c6d119c1029e67080a7046e0614670802902d5029e04f8ce1034e0284026814310361d7c0148b650fa22b8420e8b5c813f027c0148b90813f338405080cd06ae027c36881a719c20284026814310361dc405340a1811e3384050802502864b3440d87df09b6093a050c7370052069c67086ff014231d45b28b03036208dc0b48bb102aa4222050cce1030a338408980a117d2050c40d877100522e4411b80a7a15a30ca050c11319c216c437f80a1036208dc0aa80a715d6050c34c881b270a19f2053cce10636029a0d8c18519c1028637f802916a62b840a1881b0ebe1b44050411399c21bfc01486850022061411b81b10c1e044c8448ae0836333843fc8b908357069c5b290ad17fd069e0108ce0834713dc07d41a197ca064c5f441979bb207c20b5cae101de2e320aac60f088e03ea095c11d046e2ad4a15935682470dbc16f41199a4603bc59f410b8bfa071207dc10b0daa03ea085c16b01f604ac91586df021604646298bc1195e048c37d8405181d048e9fc80fa823303ec955811901f604ac36388f90fd1046607d86d50256055407d802927f21bec36386b5023218ec1a48123114a2b7457f83e10346065c11b85d5287a06841ba41a3825641b411b81978ee607e458841238052046407d812b27f218ec1b581930862048c5b0831b1c9a37fc15285990fa1048e31d870701f604ac0c98431063605548fa93f90df6065c091411982aa03ec5738b4d12022eac09593f903261bec1b5843123ea2e8418d8347032e2f0c2d58639059a4a3c11b81770baa04641ba4197863616c483690df01f208dc85687710cde48220b5c54b01f50556085870702aa1abc07d93410ea90556359812b0d5e) (ReplayFast.packedGroup 6 0x10c034823f120e0d1c1a28024815f04f401d40ad8052033202cc0510ae6021a001c0f10dda23ac4fd8843015a03640bf8a010d9207f434a92af025222ac057848f087a1acc33183370fd622fc07a8559290e06dc539853701b603ec2fa82870a72000c448850d00b103c648989fa81df1b243ff80b281733c7c70982c71e5502be056866311d60364957802903aa03bc07f80b911420a8c132919d015d03be3318a010626124ca0940b98aee22fa056c8d9015a02e495780d901dd02b606c92af11b202b4077c58f139d02b605680ba81db01fc11f808681d713d407d40e98ab602ea071c189002101c62b9807e800b00140384069800a01a205ac0050169038600280ec815f001405740db800a04e2066c0050e99032600283d68173001405c40bf800a252a05ec005060502ee0028ce0816700149ae40b1800a4d62053c005131d028e00289b8813b00144df4091800a342a047c0051901022e0028bd6810f0014593407f800a2e1a03ec00519a901ee0028c6680e7001467f406d800a33aa032c0051311018e0028abc80c3001456a405b800a2b6a02cc00514dd01460028b44809b001469a404b800a2fd201dc0051849009e0028afc804b00145d44021800a2b9200cc60101f5004e13b80058026001400c803b088e01ca00cc013023a08dc0a1881b00520092009c0130076008434c84e9000a1cdc009802100323a6c1ed88610076091c317838d004e158c2c78717095a094c05f4027902a12bc4818717027d006600c801300761a6401080270c561dfc52988af193e3b9c3fd83f90466273c40a812f27d20a6a013c0130076006401092cd000a050c41087ab01f6009c6718d271a46053c6814027800a050c412879710421b9c0368027010e507480640198042004c01d86990462006407d80ab0a2201442c588f500b204d48ff8df7008a15c41c386c48043016c010804d002600ec0a1881b0f06001444c89dd15ae012c03f900c80b701340108013007600143508ad7004e019403d404d80421bfc93d81850496149c014896280430044028856d030a08dc009803b0286206c3b88021005202ca009c01307b6111c2a480050e6e021c4ee804d0c5e01845ee86a7103620943b887830f2e012c02d823725d62542026c013088e008400286a1009a2b5c44c8065004d01860098449048e00841ed85530c5e152435b84ad06a617e2009c447000a154c030802700260084031806d0c0601f42b9829f19d901f6002844700c2009c2a9806300da27740438a4917da05042a48d0280c700144ee900d010e1cdc01486a10d52206c41088250ee21b9c3cb93d71f76018c9cc8097222a507426780eb07c20f940c1809d13462924081854917da01f411e82390236057c08a8d030936123408c84571b75021e010800513cd018e0108029000a42c4067941d16d1018600980210b59012e00281ac8027111c028855300c6001480689dd15ae0a9c03d80270042013403080cd0ae61a641c68c9f18be28b415f804b0ff607e406b89cf1dfe03c4009407b800a40340028021009a050c412879710421b9c06680630ae6507462f406380521a8403d4061800a021a028c0050e6d013e457818a804b06346a7400784d6044406b4005804a00840148007000a15cc027400580c20474028808b048e018c003800501f611242b78011026a0e3431280be800b022c0a1881b0fbe001c6fa85a308f601441238061023a18bc3c183db0b8615bc2b980111d36038c0478177239e0a9417780050c4d023e0e381b48117050c40d87df00a2018408e83db000e022c04d8449036e03ec0f282191bea50e46ef85730cd61a840488c7d1a560ec4988869d01920c5c131408b8286206c3ef806d000e170c70884870b8a168c0458553089a10dc2b982711a55022e02886a10122110c036814310361f7c00385c50b46121c708857326ea05146954063800e49ec0314061804a08dc03689850285001e01080610c12001c2e180290255001e01280610c12050c40d87df01160d2c05183d3011e0db40a1881b0f061f7c1b780610c12014416186a1090e25fc0bb8e11239e33d40a6827f05b2001c1d88090811f028c045834b00a20064008856d0022050c40c9375014e03840478cca8147028c008856d090e4b3467240a380a20f6c430808b069619ec0a1881b0ee21f7c030838d01464b3438b80bf046e481c05840a3895e00ca045c14310361f7c03086090d32359c33e406181160144014802116c6319444c806117f9022e04580511846037444c8d44811702f4045806180c20b7a045c05101b602f41a380bb0032065444c8983130e334c67480250d063f0481580a31032209401f823704761e5c9668cf70b4a107c045851f021a004408280bf0e260c5c9e5812681b702f41a383fd01760144026814325f6206c11b87df023a22647088cfa817b014401481210dd215d444c8a70817701b401240b1983e42b45c040a78ada013a050c563002101460778050813f1594008409786320f8a047c5a701171a0c2364051804a050c40d87df00da022c2b980511c222c8a028c025011615cc0368029090e4b34028408b804a170c3508029090e2cfc1dd807da59a01ee04e80dd00f6033405e814310361f7c3b88783215a01f459e8d2500ff427c0bb897e80fb08fc7088b4080f7037404e8d33168a)) (q (ReplayFast.packedGroup 6 0x2bc0148121068e00bc04780a3004a0b0c3098033017e042c2d284db0d0e499482087dd0fce08ec28f852121161e5c04b824102420d1c0a3801520ae1d7415780e5079e0f940c04033801618bc34a85b7235619f41148e06805f4a4c012c0af0052009436580ad068e014401780690f0e08fc05f90ad0d2a16dc70e91850ede1afc025877921160f7c07282a50c52195c0d4894309ca1acc04885610f9a083406d402f804a014403686cb000618b401c80bf01d203d47e480a500c202340058445012211e42238511017a01e47194025815a02bc1a38051011e0c6c0128069047e1e1c2a780bf259a012a012c051063641b431685b1013a01b405782370c42153c2b7804b004a112c082402187b60082016c02f0065008e6b4892480430a040db80e30136477412180250061006600893d3013d003e02e80688017152c00580690a92003c02e8026801f000c007854b0a9202f2007c00f0a92040a007c0230a9a152c00c80db004200b421c80a122e63b2473a800f02b2086478a40218a92152c00c80db1f26002c01040238a9603a2010ce9b089a39d40228dc5001e057c8898f148017153401d85490016152c00c819d089602cc1ea80488017152400185110a9602f400c803b033a036c005801b0832108401185370d6a18b401040238a96152400180bd0a22008c01b80bf0b5e4ca201bc549000614442a580bd01b6002c01b800e801700ec2a58549000602f428880190a7e14e429e800b0047358473a80b91ce1002ea41809f033a0ff406d800b1f563bd46e2855f21c23ea478a8125083210847f492ad27b9002e04f8041017235e42228023009e3b8c550800b017d01066db8fa11de6057c2af8f0f1f3e444c03a8081020100ee2a580db0a92000c05e85111f2600ec0b38da9017214f47c2403b8a9200ec07b874e80771524020854b01b6000c05e8511008e39b400c8f0902b23ad4a4181af016a15cc0604037802e0322011cdbf0abe370a00cc54b230a008c22580188047006434f80230a92153405981950006511428880bd00be00eca27922108ca487464781490a32448c00982bf2532038c070803701721c7a01dc0190a9202cc00180bd0a221534a2280db0076014c0f0867880a7006400180bd0a221a7c0118049008201dc35981af01860314232906901c604946478013001a16a201dc0190a9a02cca22805f0a92000c05e851101b61a7c78484650cfa05242e7800d003500660148018804f000c0644021a64e03a40504019804e152c0108549004600ec034812101ba08fc00c403b8a9600840138549004601c4034823f0ae600ec00cc3470b76241c0298018804f152c01180588043032401180690a9200a402e80cd0042014401385bb0ae603b2066c029019a01a411f80690192152402e85bb015d042605e85111c61041e34a80be80a7014c00941058d320c92070c013017a14447b78fa9094a0382080c02d2772013c04f40898112004207cc2050e05020e0418882818301fc08f806280cf019c7878f1501723612033c06701a203646c340679b0602ec788405b8036224405d80d900cd0036223874f018a0a5414780f70186010424c8f070182448c0db83d500b602fc05e800c8183111c3a780c301f219dc0598d7f00b70ecc40140438182016c02140c1888e1d3c07b82610082111422581af036e1acc33e93610505016e223874f01ee010407c86b3036e111c130867d00be03e435780b3088e1d3c06180c11afe0ed2021c10123ea111c3a780c5253203dc06080410932004c082804310ca018c02d84a503463e32080c4470e9e030c080410581b6111c3a780f70182098402084990cfa017c8d18865013e018c02d8643034639b475a81591e1104062d8906d24de49642cc40379ce236dc75f8037020e056c09387190dea089c4a48f0f1eee4bbc7eb40cb8d8e1afa003c8d9021204142d7868f088a112c223855500d602942a5867d0d8e01ac347938711b23f1c13c8031022e244c45a86e5051e0a2c003847101960692003c2130202001c5338a5d14b6298c52f840513a1041603585af0d1e19f497a844511b2041435786b11e0e149408b819a820b244c2aa868f088a111c2a587b508e24e1c359944f1ea6054a003cd4b0172001a081c0030a2104066a380b91a9903fe2b9807c81f7000c24b8510803302fc00c806881eb00bc0048d5681e7121407d40f1891203ea077c45101f5036623e80fa81a311fc07d40bb890603ea05cc48101f502ae27e80fa80f3115407d405d8c1603ea027c55b0971010e2ad818e802315a4008402f895e0042015c187002100962588010803b164400840098b1e0042003c0b9000e387c1628e28800f01e4164400380064d0c05d86c900061a6493d800700521afc0c586330c62073400487690cc50026001869924f6001c06087fb139d001e34c87fb193e001a001c0090d1a15440c98003005221ac74b913b1d360074a2a4009804a004c31580ef005e002433b804e8013536c004948b00b900263158621095e536c45780090d920adc01587310b22273c387913a8057536c15b802b00861aec83440438aca207c2f09260805f03bc01280130c561b240558a530cee536c310804301a200bc220893b0966199439880d32461034615c8ffd042a1cc2021cd7701a22bc4220402580520334077805901de) (q (ReplayFast.packedGroup 6 0x8dc8368cd0805f308c5ea8a33080a334a016c023005e000c0128027005a00fc005803b026600cc018402d806e00e40d1802c807f003c01480230006011447c80270012002c0208055003e009421f8ebf1d9202e46b8844b001a1acc48440358052002c01389df00a600a4090802303ee00a41378029024210144b2401f8046035406980350091006e07d801a801f0094007801f0092008ca09805c803f01140058047003d003e011802500520104022853b1d0a1134510806300b90006020804500461af4005800f03c60002019c5730065006e02d804b003500be01f8573005d00ae3bd877d0ee21e0c3c88056802b00ac00a400d801a005202cc061002900f601e80148097012c06c80bb1abd012e6b180d11ce5004e0098d72808f139c02340218076016402584528033008400c4037815603ac01b4019963a02ac592400f8032003a000c0cb0001007e00f800080c70c340004061803205c202fc019033100f601e800080bb0064401800080b300642c04053803209ea028c50b0001013e00c85f0809b48ac000404b80322642024c7290001011e6628000808b1b1c00040418d1a000201fc019175900ee00c80928073006462e40378032319201ac01907f500ce00c8a0a80630064508402f80322eca016c01918fd00ae09b8000804f155400040258aa20002003c0070001008e36a8000804303ac0d18b4280334aac0004015a3ea0002009cec301a23b22007c6bd0d7e44744b64009800215440c98510800b021404440018002002c07f800f0d96001404a80b2800b02cc000800b0ab200a400980a7001e0f5406d856d088e123424d8497230a224c00a83df07e6001407c840f082600243248830802b003c057802900fe000c0398069230a022c099868b068e0194000802f017e3fc493284db0b4a3b0c75d8ec91c8600fc11d87dd135610d422c83ed07d6140c08d814a802715cc000400f800215cc0138001005202bc001807f002615d400c800f01160084005807d001e022c345807b015e0f840018013017a00a403f80e9004e10043c787910f061df43d485e329c600540bb8267017e027c34a8a228043018c03d800b00fa101406d868b07c208dc05e8347062e0c6c04383db004207942cd8281067605dc3bd87a70f8a477ca7180150a5e00fc9839189024d00861ed83e10f021bdc0bb826705024f54172400f8002000c00980bd00f615d403180e9003208dc28880a7004e003c18d8087062e002c2ac83b1040e00847848219054500862cd83ff1f223dfc004826a801f0064000800b00fa004c00180bd0a2200a403d807f004e02bc00780bf286601e40738f84801f003c32c90ef100a201c40681f903f607a43b887a90f2e42c407880f3012e00fc0778150801f4e2400740198002000c00980bd00f600a403f80af001601f42ba8063014e009c85687750fc61eac00a80bf004200640454021a15a1dc43c7876f21160f842a78d3908060c6c0bb81e50502021a00cc003259a058460a8068802b01e400b80f28027111c057802900fe0d1c005807d00f601940138001000601a400a808b0aa6036c00992cd017e3fc426d85a524ca1a1c3ee87e7048208ec820878b0f2e147c2908097203e07d406f83e50bd611640a54013800201a407480b3015e009c014807f00f600540458347001601f403280a70006004c48382410476006405f8ff109b618e434387dd1e7222ec3c582a90a3e148406f83a280331a6400c4015801601f4202803480030004001804c8003000401086cf002a004c0108001005204840578069013a008c0bf869501d20cc41a386cb0c92064400e800901ae00941738237120d009604c80b280470054009806900da009405f401180f23e8a000c00b012201b42b780b1016602bc0148121068e023c04e8021058600540098003004601a401280bf0d2a0044015890d0482006405e8e110fba1f943ef908b0f5a1eec40286590ab203cc07881570002354c1f284c50c2a039200cc44908860064071806f045a00c2015c3db0c9a01742a980db001603ec246849b261a1adc0ce8166802300540098029015e01b40018021001602440118069004a02fc2d3856f01660f6c0908347011e0274016805d0892154c06d80110c2e1fcc3be93630ffa08dc02586b7093609fca0a893f091a537c47f81db0031004634a856f093e004405089070056038c004823713922c3438b89af05ce0a4404180b7233100b643e865528822012012c6390bfa0574402887d0a89008e223806b017a02fc31c85ab0d0e01e400b81e70a89008600a8013015e00a4011808f00a2008418d82a700d239340259389017e13cc223801680471b2c00a8013015e00a40908051068e008c05f91850096009401783df29121e143be802d012a036a016cf65005900be34a9164804b005400980af00a200a4090918500960a9c051806d0d960184046802f019e08bc3ba876f07be0fac3b187ef2116009416882cf239e186c11e8239063a128c2508178805f01440368061011a00a400180b501b6154c1df80a50211008e07480150046004c0578051005204841a386390b564a3c0bb8445003100b60058090804b18e408386be804702bc0148015002601a4010c1210e4e014200ac025013a03a4059800b002a111c2d880210ab200b4011401580d2002c04880e90162) (ReplayFast.packedGroup 4 0x1e000c0208027001a003c00c80290022000400480590046009c0058051000a037401a8041003e009421f800300ce001c00d8013006200ec4ff40118032016401180270016014400280410052007c0078025087e005400d819e800b003c026801900b2009c01180410052002c00f800f004a10fc0018009000a019c006c00d0b9e010a002c00f003200a400480270082008c005801f004a10fc0018021009e001c02f80ab002100060138023001e007c0018041008a095431a949f00021af42e4800d000a007447f40078006009c00c804f001e009400b800700bd006601a800f004a008c0018045001623e4013802d006600fc06380fd003203ac055802e8033006401b803900561ff201bcbcd03462fca019c02d001e008c001804511f2009c01a80250082002c01980dd288e00dc01d8aed17e6068c473831b08021e4c3c780170f062fbca44803d17e100ee1f080390266031c4f68a4f2646005c3c940399656342418d8dff0a9e1bac683403780464fac5154033805a003c0118003008a23e40138035004a01040058573005e02ac01989fd15d207e488a86bd0e161e52019c003004600bc01980a913d20c6c45c8dff054a16645184033868a04cc0fc8c1716320f8418d87731bfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35912 : (runProg 6 (evenMask 217) (s35912,get4 s35912 0) p35912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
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
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h98 h102 h106 h108 h112 h116 h119 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R Z4814 u93 93),Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5514 u93 93) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2669,Z6926,Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4960,Z958,Z958⟩,⟨Z1828,(R Z5636 u112 112),Z1828,Z1828⟩,⟨(R u57 Z3020 57),Z7190,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4324,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5236 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2049,(R Z5789 u112 112),Z2049,Z2049⟩,⟨Z3376,Z7439,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4539 u102 102),Z621,Z621⟩,⟨Z1369,(R Z5368 u102 102),Z1369,Z1369⟩,⟨Z2412,(R Z6783 u28 28),Z2412,Z2412⟩,⟨Z3589,(R (R Z7739 u28 28) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4844,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1651,(R (R Z5538 u93 93) u102 102),Z1651,Z1651⟩,⟨(R (R Z2766 u119 119) u125 125),Z6976,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4204,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4987,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1874,Z5675,Z1874,Z1874⟩,⟨Z3071,(R Z7226 u119 119),Z3071,Z3071⟩⟩,⟨⟨Z454,(R Z4372 u93 93),Z454,Z454⟩,⟨(R Z1203 u20 20),(R Z5263 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),Z5833,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨Z1393,(R Z5419 u93 93),Z1393,Z1393⟩,⟨(R (R Z2479 u44 44) u64 64),Z6834,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3647,Z7824,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R Z4876 u112 112),Z884,Z884⟩,⟨(R u65 Z1704 65),(R Z5572 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2847 u63 63),(R Z7048 u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4255,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1075 u93 93),(R Z5022 u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u46 Z1933 46),Z5699,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7275,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z522,(R Z4416 u93 93),Z522,Z522⟩,⟨Z1232,(R Z5294 u112 112),Z1232,Z1232⟩,⟨Z2232,Z5866,Z2232,Z2232⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),Z4674,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1438 84),Z5449,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2556,(R Z6872 u116 116),Z2556,Z2556⟩,Z3696⟩⟩,⟨⟨⟨Z156,Z4028,Z156,Z156⟩,⟨Z909,(R Z4926 u102 102),Z909,Z909⟩,⟨Z1791,(R Z5603 u102 102),Z1791,Z1791⟩,⟨(R (R Z2926 u116 116) u119 119),(R Z7084 u74 74),(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4288 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,Z5200,Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5730 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4494,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1316,Z5340,Z1316,Z1316⟩,⟨Z2336,(R Z6743 u74 74),Z2336,Z2336⟩,⟨Z3530,(R Z7647 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z749 71),Z4747,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,Z5478,Z1554,Z1554⟩,⟨Z2626,(R Z6895 u74 74),Z2626,Z2626⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z796,Z4826,Z796,Z796⟩,⟨Z1634,(R Z5524 u93 93),Z1634,Z1634⟩,⟨Z2677,Z6939,Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4968 u93 93) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5643,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u57 Z3033 57),Z7197,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4342 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5243,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,(R Z5799 u112 112),Z2054,Z2054⟩,⟨Z3384,(R Z7448 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4545 u102 102),Z632,Z632⟩,⟨Z1375,(R Z5383 u112 112),Z1375,Z1375⟩,⟨Z2438,Z6794,Z2438,Z2438⟩,⟨Z3611,(R (R Z7752 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4851 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,(R Z5553 u93 93),Z1655,Z1655⟩,⟨(R (R Z2771 u119 119) u125 125),Z6985,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4211 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1038,Z4993,Z1038,Z1038⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7233,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4394 u93 93) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1212,Z5277,Z1212,Z1212⟩,⟨Z2204,(R Z5841 u112 112),Z2204,Z2204⟩,⟨Z3437,Z7513,Z3437,Z3437⟩⟩,⟨⟨Z681,(R Z4652 u112 112),Z681,Z681⟩,⟨Z1424,(R Z5429 u93 93),Z1424,Z1424⟩,⟨(R u57 Z2515 57),(R Z6843 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3654,(R Z7835 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z3996 u93 93),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z892 84),(R Z4883 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5587 u102 102),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2851 u63 63),(R Z7057 u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4260 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5705,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7285 u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z535,Z4434,Z535,Z535⟩,⟨(R u57 Z1248 57),Z5300,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6716,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3498,(R (R Z7596 u28 28) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),Z4702,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5455 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6881 u116 116),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3722⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4042,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z928,Z4931,Z928,Z928⟩,⟨Z1799,Z5617,Z1799,Z1799⟩,⟨(R Z2930 u116 116),(R (R Z7128 u28 28) u74 74),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4294,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1124,(R Z5211 u102 102),Z1124,Z1124⟩,⟨(R Z2024 u119 119),(R (R Z5735 u102 102) u112 112),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3337,Z7336,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z579 108),(R Z4522 u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5346,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6752,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3546,Z7668,Z3546,Z3546⟩⟩,⟨⟨Z768,(R Z4773 u102 102),Z768,Z768⟩,⟨Z1559,Z5485,Z1559,Z1559⟩,⟨Z2635,(R (R Z6900 u74 74) u119 119),Z2635,Z2635⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u112 112),(R Z4831 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1639,(R Z5528 u93 93),Z1639,Z1639⟩,⟨(R Z2691 u20 20),Z6950,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z269,Z4108,Z269,Z269⟩,⟨(R u84 Z1007 84),(R Z4975 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1849 108),(R Z5657 u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z3047 121),Z7204,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4347,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R Z5251 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5818 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3390,(R Z7472 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),(R Z4594 u112 112),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1384,Z5394,Z1384,Z1384⟩,⟨(R u127 Z2443 127),Z6811,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3616,(R Z7760 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3927,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4855 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5561 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2809 126),(R Z6996 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4226 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,(R Z5004 u102 102),Z1049,Z1049⟩,⟨Z1914,(R Z5689 u112 112),Z1914,Z1914⟩,⟨(R u126 Z3203 126),(R Z7248 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z500,(R Z4400 u93 93),Z500,Z500⟩,⟨(R u84 Z1219 84),(R Z5285 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2212 u44 44),(R Z5847 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3446,(R (R Z7529 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4659 u112 112),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u84 Z1428 84),Z5435,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2538 121),Z6849,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4006 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z4887 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,Z5592,Z1770,Z1770⟩,⟨Z2888,(R Z7068 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5038 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5721 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3305 126),Z7296,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z543,Z4456,Z543,Z543⟩,⟨(R u121 Z1276 121),Z5318,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6724,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3505,(R Z7626 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),Z4734,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),(R Z5459 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u98 Z2596 98),(R Z6886 u74 74),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4064,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),(R Z4941 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1813,(R Z5625 u112 112),Z1813,Z1813⟩,⟨(R u57 Z2946 57),(R Z7153 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4304,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1128,(R Z5223 u93 93),Z1128,Z1128⟩,⟨Z2036,(R Z5740 u102 102),Z2036,Z2036⟩,⟨Z3352,(R Z7357 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4528 u102 102) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6759,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3564,(R Z7690 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z773,Z4780,Z773,Z773⟩,⟨(R u127 Z1586 127),(R Z5490 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2660 u116 116) u119 119),Z6906,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u112 112),(R Z4838 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1644,(R (R Z5534 u93 93) u102 102),Z1644,Z1644⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4196,Z287,Z287⟩,⟨(R u84 Z1017 84),Z4982,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1857 98),(R Z5661 u102 102),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7217 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z4358,(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨Z1191,(R Z5259 u102 102),Z1191,Z1191⟩,⟨(R Z2081 u112 112),Z5823,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z654,(R Z4623 u112 112),Z654,Z654⟩,⟨Z1389,(R Z5400 u112 112),Z1389,Z1389⟩,⟨(R u46 Z2456 46),Z6818,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3620,(R (R (R Z7768 u28 28) u116 116) u119 119),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,Z4870,Z869,Z869⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5567 u93 93) u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2826,(R Z7040 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),Z4244,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1070 u93 93),(R Z5008 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1922 u102 102),Z5694,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3247 127),(R (R Z7255 u28 28) u116 116),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z514,(R Z4408 u93 93),Z514,Z514⟩,⟨(R u84 Z1225 84),Z5289,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2222 108),Z5855,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3469,Z7572,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z4665 u112 112),Z705,Z705⟩,⟨Z1433,Z5445,Z1433,Z1433⟩,⟨(R u121 Z2547 121),Z6866,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z4901,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1782,(R Z5599 u102 102),Z1782,Z1782⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7075 u74 74),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4284,Z334,Z334⟩,⟨Z1107,Z5051,Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R Z5726 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,(R Z7305 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z547,Z4478,Z547,Z547⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5328 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6733 u74 74),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3521,Z7638,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4740 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),Z5473,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2619,(R Z6890 u74 74),Z2619,Z2619⟩,Z3762⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,⟨(R u84 Z947 84),(R Z4955 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1817,(R Z5632 u112 112),Z1817,Z1817⟩,⟨(R u121 Z2957 121),Z7176,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4316 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5229 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,(R Z5745 u102 102),Z2044,Z2044⟩,⟨Z3359,(R Z7413 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z602,(R Z4532 u102 102),Z602,Z602⟩,⟨(R Z1364 u28 28),(R Z5364 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6774,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3572,(R Z7716 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z777,Z4793,Z777,Z777⟩,⟨(R u127 Z1598 127),Z5495,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2664 u116 116) u119 119),Z6920,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z785,(R (R Z4815 u93 93) u102 102),Z785,Z785⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5515 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2671,Z6927,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4080 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4962,Z969,Z969⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨(R u57 Z3021 57),Z7191,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z386,(R Z4326 u102 102),Z386,Z386⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2050,(R Z5796 u112 112),Z2050,Z2050⟩,⟨Z3378,(R Z7442 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4541 u102 102),Z625,Z625⟩,⟨Z1370,(R Z5369 u102 102),Z1370,Z1370⟩,⟨Z2423,Z6786,Z2423,Z2423⟩,⟨Z3591,(R (R Z7740 u28 28) u119 119),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4845,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,(R (R Z5539 u93 93) u102 102),Z1652,Z1652⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z6980 u116 116),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4206,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4988,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1877,(R Z5680 u112 112),Z1877,Z1877⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7227,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z457,(R Z4374 u93 93),Z457,Z457⟩,⟨(R Z1205 u20 20),(R Z5264 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,(R Z5838 u112 112),Z2189,Z2189⟩,⟨Z3428,Z7507,Z3428,Z3428⟩⟩,⟨⟨(R u46 Z665 46),(R Z4649 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1421,(R (R Z5420 u93 93) u102 102),Z1421,Z1421⟩,⟨Z2507,(R Z6837 u116 116),Z2507,Z2507⟩,⟨Z3649,(R Z7825 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4878,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5573 u93 93),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2848,(R (R Z7051 u74 74) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4256,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5029 u112 112),Z1076,Z1076⟩,⟨(R u46 Z1939 46),Z5700,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 (R (R Z3261 u119 119) u125 125) 127),(R Z7276 u116 116),(R u127 (R (R Z3261 u119 119) u125 125) 127),(R u127 (R (R Z3261 u119 119) u125 125) 127)⟩⟩,⟨⟨Z523,Z4422,Z523,Z523⟩,⟨Z1235,(R Z5295 u112 112),Z1235,Z1235⟩,⟨Z2233,Z5869,Z2233,Z2233⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),Z4682,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1440 84),Z5450,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2560,Z6875,Z2560,Z2560⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4030,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,Z4928,Z910,Z910⟩,⟨Z1793,(R Z5604 u102 102),Z1793,Z1793⟩,⟨(R (R Z2927 u116 116) u119 119),(R (R Z7097 u28 28) u74 74),(R (R Z2927 u116 116) u119 119),(R (R Z2927 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4290,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1119,(R Z5201 u112 112),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R (R Z5732 u102 102) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,Z7332,Z3328,Z3328⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4502,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1319,(R Z5341 u102 102),Z1319,Z1319⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z6746 u74 74) u116 116),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3531,(R (R Z7650 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z751 71),Z4748,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R Z5481 u112 112),Z1555,Z1555⟩,⟨Z2629,(R Z6896 u74 74),Z2629,Z2629⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R Z4827 u102 102),Z798,Z798⟩,⟨Z1635,(R (R Z5525 u93 93) u112 112),Z1635,Z1635⟩,⟨Z2678,Z6941,Z2678,Z2678⟩⟩,⟨⟨Z247,(R Z4095 u112 112),Z247,Z247⟩,⟨(R u84 Z1001 84),(R Z4971 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1845 98),(R Z5654 u102 102),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z3034 57),(R Z7200 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4343 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R Z5247 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,(R Z5800 u112 112),Z2055,Z2055⟩,⟨Z3385,(R Z7450 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z638,(R Z4546 u102 102),Z638,Z638⟩,⟨Z1376,(R Z5390 u112 112),Z1376,Z1376⟩,⟨(R u127 Z2439 127),Z6795,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3613,(R (R Z7753 u28 28) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4852 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,(R Z5555 u93 93),Z1656,Z1656⟩,⟨(R u126 Z2800 126),(R Z6990 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4212 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1041,Z4994,Z1041,Z1041⟩,⟨Z1897,Z5685,Z1897,Z1897⟩,⟨(R u108 Z3107 108),Z7235,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4396 u93 93) u112 112),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1213 84),(R Z5278 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R Z5843 u112 112),Z2207,Z2207⟩,⟨Z3441,Z7515,Z3441,Z3441⟩⟩,⟨⟨Z686,(R Z4654 u112 112),Z686,Z686⟩,⟨(R u84 Z1425 84),Z5431,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R Z7846 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3998,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z894 84),(R Z4884 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5589,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2878,(R (R Z7058 u28 28) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4263,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5034,Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5718 u102 102) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7292 u116 116) u119 119),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z538,Z4440,Z538,Z538⟩,⟨(R u121 Z1265 121),Z5303,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6717,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3500,Z7613,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),Z4712,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5456 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z6883 u116 116) u119 119),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3742⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4060,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z935,Z4933,Z935,Z935⟩,⟨Z1803,(R Z5618 u112 112),Z1803,Z1803⟩,⟨(R u57 Z2939 57),(R (R Z7130 u28 28) u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4300,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1125,Z5214,Z1125,Z1125⟩,⟨Z2030,(R (R Z5736 u102 102) u112 112),Z2030,Z2030⟩,⟨Z3339,Z7337,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),(R Z4524 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5352 u102 102),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6753,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3547,Z7673,Z3547,Z3547⟩⟩,⟨⟨Z769,Z4776,Z769,Z769⟩,⟨Z1564,Z5486,Z1564,Z1564⟩,⟨Z2637,Z6901,Z2637,Z2637⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z807 u112 112),Z4834,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1640,(R Z5529 u93 93),Z1640,Z1640⟩,⟨Z2719,Z6952,Z2719,Z2719⟩⟩,⟨⟨Z270,Z4112,Z270,Z270⟩,⟨(R u84 Z1008 84),(R Z4976 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,(R Z5658 u102 102),Z1851,Z1851⟩,⟨(R u121 Z3048 121),Z7210,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5819 u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3412,Z7474,Z3412,Z3412⟩⟩,⟨⟨(R Z651 u93 93),(R Z4595 u112 112),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1385,(R Z5397 u112 112),Z1385,Z1385⟩,⟨(R u127 Z2444 127),Z6813,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3617,(R (R Z7761 u28 28) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,(R Z3931 u102 102),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z4856 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z5563 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),Z7017,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4227 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1053,(R (R Z5005 u102 102) u112 112),Z1053,Z1053⟩,⟨(R Z1919 u102 102),(R Z5690 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z3208 126),(R Z7250 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z503,(R Z4402 u93 93),Z503,Z503⟩,⟨(R u84 Z1220 84),Z5286,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2213 u44 44),(R Z5848 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3447,(R Z7559 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z702 u110 110),(R Z4660 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1429 84),(R Z5436 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z6851,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4889,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z5593,Z1771,Z1771⟩,⟨Z2897,(R Z7069 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z331 71),(R Z4272 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5039 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5722 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7297 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z544,Z4462,Z544,Z544⟩,⟨(R u121 Z1277 121),Z5319,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6726,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3506,Z7634,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),Z4736,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),(R Z5460 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u98 Z2605 98),(R Z6887 u74 74),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3756⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4065 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z942 u20 20),Z4944,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,Z5626,Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R (R Z7156 u74 74) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R (R Z5224 u93 93) u102 102),Z1129,Z1129⟩,⟨Z2038,(R Z5741 u102 102),Z2038,Z2038⟩,⟨Z3353,Z7378,Z3353,Z3353⟩⟩,⟨⟨(R u108 Z592 108),(R Z4529 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6762 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3566,(R Z7692 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z774,Z4787,Z774,Z774⟩,⟨(R u127 Z1588 127),(R Z5491 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6915 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z4841,Z811,Z811⟩,⟨Z1646,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1646,Z1646⟩,⟨(R (R Z2743 u54 54) u61 61),Z6971,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4198 u93 93),Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),Z4983,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 (R u98 Z1859 98) 108),Z5672,(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨(R u121 Z3058 121),Z7220,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z443,Z4360,Z443,Z443⟩,⟨Z1197,(R Z5260 u102 102),Z1197,Z1197⟩,⟨(R (R Z2082 u102 102) u112 112),Z5825,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3422,Z7501,Z3422,Z3422⟩⟩,⟨⟨(R u46 Z656 46),(R Z4624 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1390,(R Z5401 u112 112),Z1390,Z1390⟩,⟨(R u46 Z2458 46),Z6822,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3642,Z7777,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3976,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z4871,Z873,Z873⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5568 u93 93) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2828,(R Z7042 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z317 7),Z4246,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R Z5009 u102 102),Z1072,Z1072⟩,⟨Z1923,Z5695,Z1923,Z1923⟩,⟨(R u127 Z3256 127),(R Z7263 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z515,(R Z4410 u93 93),Z515,Z515⟩,⟨(R u84 Z1226 84),Z5290,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2223 108),Z5857,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R Z4666 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1434 84),Z5446,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2548 121),(R Z6867 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4922,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1787,(R Z5600 u102 102),Z1787,Z1787⟩,⟨Z2920,(R Z7077 u74 74),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),(R Z4285 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1109,Z5054,Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R Z5727 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7308,Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z4486 u112 112),Z548,Z548⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5329 u93 93) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6737 u74 74),Z2295,Z2295⟩,⟨Z3522,(R Z7641 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),Z4742,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R Z5474 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,(R (R Z6891 u28 28) u74 74),Z2620,Z2620⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4072,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z4957,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,(R Z5633 u112 112),Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z7181,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4318,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5231 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2046,(R Z5747 u102 102),Z2046,Z2046⟩,⟨Z3372,(R Z7421 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z605,(R Z4534 u102 102),Z605,Z605⟩,⟨(R Z1365 u28 28),(R Z5365 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,(R Z6777 u116 116),Z2401,Z2401⟩,⟨Z3574,(R Z7725 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z778,Z4801,Z778,Z778⟩,⟨(R Z1600 u93 93),Z5496,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2665 u119 119),Z6921,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,(R (R Z4819 u93 93) u112 112),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5521 u93 93) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2672,Z6934,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4086,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z997 84),Z4963,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1839 u34 34) u44 44),Z5639,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u57 Z3022 57),(R Z7192 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4334,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5240 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5797 u112 112),Z2052,Z2052⟩,⟨Z3380,(R Z7443 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z626,(R Z4542 u102 102),Z626,Z626⟩,⟨Z1372,(R Z5370 u102 102),Z1372,Z1372⟩,⟨(R Z2425 u63 63),Z6788,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3593,(R Z7749 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4846,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,(R (R Z5540 u93 93) u102 102),Z1653,Z1653⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z6981 u119 119),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4208,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7228 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4378 u93 93) u102 102),Z461,Z461⟩,⟨(R Z1207 u20 20),(R Z5265 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2200,(R Z5839 u112 112),Z2200,Z2200⟩,⟨Z3430,(R Z7510 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z667 46),(R Z4650 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1422 84),(R (R Z5424 u93 93) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),(R Z6839 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z7826 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3990,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z887 u20 20),Z4880,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5574 u93 93),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R Z2849 u63 63),(R Z7054 u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4258 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5031,Z1077,Z1077⟩,⟨(R (R Z1947 u34 34) u54 54),Z5702,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7277 u119 119),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z525,(R Z4426 u102 102),Z525,Z525⟩,⟨(R u57 Z1239 57),(R Z5296 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R Z6713 u74 74),Z2234,Z2234⟩,⟨Z3493,(R Z7594 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1443,Z5451,Z1443,Z1443⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z6876 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3718⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,⟨Z915,Z4929,Z915,Z915⟩,⟨Z1794,(R Z5605 u102 102),Z1794,Z1794⟩,⟨(R Z2928 u119 119),(R Z7107 u74 74),(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z5733 u102 102) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z7333 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z577,Z4506,Z577,Z577⟩,⟨(R Z1336 u122 122),Z5344,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6749,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3534,Z7654,Z3534,Z3534⟩⟩,⟨⟨Z758,Z4749,Z758,Z758⟩,⟨Z1556,Z5482,Z1556,Z1556⟩,⟨Z2632,(R Z6898 u74 74),Z2632,Z2632⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z801,Z4829,Z801,Z801⟩,⟨Z1637,(R Z5526 u93 93),Z1637,Z1637⟩,⟨Z2680,(R Z6944 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z267,Z4098,Z267,Z267⟩,⟨(R u84 Z1002 84),(R (R Z4972 u93 93) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z5655 u102 102),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7201 u119 119),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4344 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),Z5249,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2062,Z5807,Z2062,Z2062⟩,⟨Z3386,(R (R Z7451 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z646 u93 93),(R Z4547 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1378,Z5391,Z1378,Z1378⟩,⟨Z2440,(R Z6804 u116 116),Z2440,Z2440⟩,⟨Z3614,(R Z7754 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4853 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1657,(R (R Z5559 u93 93) u112 112),Z1657,Z1657⟩,⟨(R u126 Z2803 126),(R Z6994 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4220,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z4995 u112 112),Z1044,Z1044⟩,⟨Z1909,(R Z5687 u112 112),Z1909,Z1909⟩,⟨(R (R Z3119 u116 116) u122 122),Z7243,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z493,(R Z4398 u93 93),Z493,Z493⟩,⟨(R u84 Z1215 84),Z5279,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2208,(R Z5844 u112 112),Z2208,Z2208⟩,⟨Z3443,(R Z7520 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z4655 u112 112),Z692,Z692⟩,⟨Z1426,(R Z5432 u102 102),Z1426,Z1426⟩,⟨(R u57 Z2524 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3658,(R (R Z7848 u116 116) u119 119),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,⟨Z897,(R Z4885 u112 112),Z897,Z897⟩,⟨(R (R u98 Z1761 98) u102 102),Z5590,(R (R u98 Z1761 98) u102 102),(R (R u98 Z1761 98) u102 102)⟩,⟨Z2884,(R Z7061 u74 74),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z327 71),Z4266,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5036 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5719 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3301 126),Z7293,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z540,(R Z4444 u112 112),Z540,Z540⟩,⟨(R u121 Z1270 121),Z5315,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6719,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3501,(R Z7616 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5457 u102 102) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6884 u74 74),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3749⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4061,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z4934,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,Z5619,Z1805,Z1805⟩,⟨(R u57 Z2941 57),(R (R Z7132 u28 28) u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4302,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1126,(R Z5215 u112 112),Z1126,Z1126⟩,⟨Z2033,(R Z5738 u102 102),Z2033,Z2033⟩,⟨Z3341,(R Z7341 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4526 u102 102) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5354,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6754 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3550,(R Z7676 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z770,(R Z4777 u112 112),Z770,Z770⟩,⟨Z1565,(R Z5488 u112 112),Z1565,Z1565⟩,⟨Z2655,Z6903,Z2655,Z2655⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z808 u112 112),Z4835,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1642,(R Z5530 u93 93),Z1642,Z1642⟩,⟨Z2735,(R Z6957 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,⟨(R u84 Z1010 84),Z4979,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z1853 108),(R Z5659 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7213 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1177 u119 119),Z5253,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2079 u102 102),(R Z5820 u112 112),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3413,(R Z7481 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z652,Z4602,Z652,Z652⟩,⟨Z1386,(R Z5398 u112 112),Z1386,Z1386⟩,⟨(R u127 Z2446 127),(R Z6816 u116 116),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3618,(R (R Z7762 u28 28) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z4857 u102 102),Z859,Z859⟩,⟨(R u1 Z1674 1),(R Z5564 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2816 126),(R Z7020 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4228 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R Z5006 u102 102),Z1056,Z1056⟩,⟨(R Z1920 u102 102),(R Z5691 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7252 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z509,(R Z4406 u93 93),Z509,Z509⟩,⟨(R u84 Z1221 84),Z5287,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2214 u44 44),(R Z5850 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3449,Z7567,Z3449,Z3449⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z4662 u112 112),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R u84 Z1431 84),Z5437,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),Z6863,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4020,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),Z4894,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5595,Z1773,Z1773⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7070 u74 74),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4278,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R Z5040 u112 112),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5723 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7300,Z3318,Z3318⟩⟩,⟨⟨Z545,(R Z4470 u102 102),Z545,Z545⟩,⟨(R Z1282 u93 93),(R Z5320 u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6729 u116 116),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3517,Z7636,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),Z4738,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),(R Z5461 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6888 u74 74),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3757⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4066 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z943,(R Z4945 u112 112),Z943,Z943⟩,⟨Z1815,Z5629,Z1815,Z1815⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7165 u74 74) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4314 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z5227 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R Z5743 u102 102),Z2041,Z2041⟩,⟨Z3355,(R Z7390 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z593 u74 74),(R Z4530 u102 102),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6764,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3568,(R (R Z7695 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z775,(R Z4788 u102 102),Z775,Z775⟩,⟨(R u127 Z1589 127),(R Z5492 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6917,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4842 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,(R (R Z5536 u93 93) u102 102),Z1649,Z1649⟩,⟨(R (R Z2744 u54 54) u61 61),Z6973,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4199 u93 93),Z294,Z294⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4984 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u108 Z1862 108),(R Z5673 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z3059 121),Z7222,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z446,Z4362,Z446,Z446⟩,⟨Z1198,(R (R Z5261 u102 102) u112 112),Z1198,Z1198⟩,⟨(R u57 Z2095 57),Z5826,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z7503,Z3424,Z3424⟩⟩,⟨⟨Z657,Z4628,Z657,Z657⟩,⟨Z1391,Z5403,Z1391,Z1391⟩,⟨Z2463,Z6824,Z2463,Z2463⟩,⟨Z3644,(R Z7780 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,Z4872,Z881,Z881⟩,⟨(R u65 Z1698 65),(R (R Z5569 u93 93) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2829,(R (R Z7043 u28 28) u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z318 71),Z4248,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1073 u93 93),(R Z5010 u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 Z1926 46),Z5696,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 (R (R Z3258 u119 119) u125 125) 127),Z7272,(R u127 (R (R Z3258 u119 119) u125 125) 127),(R u127 (R (R Z3258 u119 119) u125 125) 127)⟩⟩,⟨⟨Z518,(R Z4411 u93 93),Z518,Z518⟩,⟨(R u84 Z1227 84),(R Z5292 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2224 108),Z5858,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3471,(R Z7588 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z4667 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1435 84),(R Z5447 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2550 121),(R Z6868 u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z4923 u93 93),Z907,Z907⟩,⟨Z1788,(R (R Z5601 u102 102) u112 112),Z1788,Z1788⟩,⟨Z2924,(R (R Z7080 u74 74) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z336 7),(R Z4286 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5728 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,Z7309,Z3323,Z3323⟩⟩,⟨⟨Z551,(R Z4487 u112 112),Z551,Z551⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5332 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R (R Z6738 u28 28) u74 74),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3524,(R Z7642 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),(R Z4744 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1547 u93 93),Z5475,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2623,(R Z6892 u74 74),Z2623,Z2623⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4074,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),Z4958,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1824,(R Z5634 u112 112),Z1824,Z1824⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7188,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4319,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5233 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5748 u102 102),Z2047,Z2047⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4535 u102 102),Z609,Z609⟩,⟨(R Z1366 u28 28),(R (R Z5366 u102 102) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z6780,Z2402,Z2402⟩,⟨Z3575,(R Z7734 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z779,(R Z4802 u102 102),Z779,Z779⟩,⟨Z1606,(R (R Z5510 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2667,(R Z6922 u28 28),Z2667,Z2667⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z795,(R Z4820 u93 93),Z795,Z795⟩,⟨Z1633,(R Z5523 u93 93),Z1633,Z1633⟩,⟨Z2674,(R Z6936 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4088,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z998 84),(R Z4967 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1842 u34 34) u44 44),Z5640,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u57 Z3032 57),Z7195,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,(R Z5798 u112 112),Z2053,Z2053⟩,⟨Z3382,(R Z7446 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z629,(R Z4544 u102 102),Z629,Z629⟩,⟨Z1373,(R Z5371 u102 102),Z1373,Z1373⟩,⟨(R Z2427 u63 63),(R Z6791 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3594,(R Z7751 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4850 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,(R (R Z5552 u93 93) u112 112),Z1654,Z1654⟩,⟨(R Z2770 u125 125),Z6983,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4210 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1032,(R Z4991 u102 102),Z1032,Z1032⟩,⟨Z1893,Z5682,Z1893,Z1893⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7232,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4379 u93 93) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1209 84),(R Z5266 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,(R Z5840 u112 112),Z2202,Z2202⟩,⟨Z3433,(R Z7511 u119 119),Z3433,Z3433⟩⟩,⟨⟨Z680,(R Z4651 u112 112),Z680,Z680⟩,⟨Z1423,(R Z5425 u93 93),Z1423,Z1423⟩,⟨(R u57 Z2512 57),(R Z6841 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7830 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4881,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5577 u93 93),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R Z2850 u63 63),(R Z7056 u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,Z5032,Z1079,Z1079⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7278,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z529,(R Z4428 u102 102),Z529,Z529⟩,⟨(R u57 Z1242 57),Z5299,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u105 105),Z6715,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3495,(R (R Z7595 u28 28) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),Z4698,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6877 u119 119),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4038,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,(R Z4930 u112 112),Z917,Z917⟩,⟨Z1797,(R Z5606 u102 102),Z1797,Z1797⟩,⟨(R (R Z2929 u116 116) u119 119),(R Z7112 u74 74),(R (R Z2929 u116 116) u119 119),(R (R Z2929 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4292,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1123,Z5210,Z1123,Z1123⟩,⟨(R u71 Z2021 71),(R (R Z5734 u102 102) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3335,Z7334,Z3335,Z3335⟩⟩,⟨⟨Z578,(R Z4518 u102 102),Z578,Z578⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5345 u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6751,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7655,Z3545,Z3545⟩⟩,⟨⟨Z765,Z4772,Z765,Z765⟩,⟨Z1558,Z5483,Z1558,Z1558⟩,⟨Z2634,(R (R Z6899 u74 74) u116 116),Z2634,Z2634⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z805,Z4830,Z805,Z805⟩,⟨Z1638,(R Z5527 u93 93),Z1638,Z1638⟩,⟨Z2683,Z6947,Z2683,Z2683⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨(R u84 Z1004 84),(R Z4973 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1848 98),(R (R Z5656 u102 102) u112 112),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z3046 121),Z7203,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4346,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5250,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2075,(R Z5817 u112 112),Z2075,Z2075⟩,⟨Z3388,Z7469,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),(R Z4548 u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1379,Z5392,Z1379,Z1379⟩,⟨(R u127 Z2441 127),(R Z6808 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3615,(R (R Z7757 u28 28) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z4854 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,(R Z5560 u93 93),Z1658,Z1658⟩,⟨(R u126 Z2807 126),(R Z6995 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4224,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,Z5000,Z1046,Z1046⟩,⟨Z1911,(R Z5688 u112 112),Z1911,Z1911⟩,⟨(R u126 Z3201 126),(R Z7246 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z499,(R Z4399 u93 93),Z499,Z499⟩,⟨Z1217,Z5281,Z1217,Z1217⟩,⟨(R Z2210 u44 44),(R Z5845 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4658 u112 112),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨(R u121 Z2535 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R Z4886 u112 112),Z899,Z899⟩,⟨Z1765,(R Z5591 u112 112),Z1765,Z1765⟩,⟨Z2885,(R Z7063 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),(R Z4270 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5037 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5720 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3303 126),Z7295,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z541,Z4450,Z541,Z541⟩,⟨(R u121 Z1271 121),(R Z5316 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2276 108),Z6720,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3503,(R Z7625 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z728,Z4722,Z728,Z728⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5458 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u98 Z2592 98),(R Z6885 u74 74),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3753⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4062,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),Z4935,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,Z5621,Z1808,Z1808⟩,⟨(R u57 Z2945 57),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4303,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,Z5218,Z1127,Z1127⟩,⟨Z2035,(R Z5739 u102 102),Z2035,Z2035⟩,⟨Z3351,(R Z7342 u119 119),Z3351,Z3351⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4527 u102 102) u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1341,(R Z5356 u112 112),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6757,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3563,(R Z7680 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z771,Z4778,Z771,Z771⟩,⟨Z1574,(R Z5489 u112 112),Z1574,Z1574⟩,⟨Z2659,Z6905,Z2659,Z2659⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z809 u112 112),Z4836,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1643,(R (R Z5533 u93 93) u102 102),Z1643,Z1643⟩,⟨(R (R Z2740 u54 54) u61 61),Z6959,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4116,Z285,Z285⟩,⟨(R u84 Z1013 84),(R Z4980 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z5660 u102 102),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7216,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4356,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5256,Z1182,Z1182⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5821 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3415,(R Z7482 u119 119),Z3415,Z3415⟩⟩,⟨⟨Z653,Z4614,Z653,Z653⟩,⟨Z1388,(R Z5399 u112 112),Z1388,Z1388⟩,⟨(R Z2449 u112 112),(R Z6817 u119 119),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3619,(R (R Z7766 u28 28) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3947 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z4869 u112 112),Z864,Z864⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5566 u93 93) u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2821 u102 102),(R Z7029 u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z315 7),Z4239,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,(R Z5007 u102 102),Z1062,Z1062⟩,⟨(R Z1921 u102 102),Z5693,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z3244 127),(R Z7254 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z512,(R Z4407 u93 93),Z512,Z512⟩,⟨Z1223,Z5288,Z1223,Z1223⟩,⟨(R u108 Z2220 108),Z5854,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3465,(R Z7568 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4663 u112 112),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1432,(R Z5443 u102 102),Z1432,Z1432⟩,⟨(R u121 Z2544 121),Z6864,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4021 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4899,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1779,Z5596,Z1779,Z1779⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7072 u28 28) u74 74),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4282,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z5043,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5725 u102 102) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩,⟨⟨Z546,Z4477,Z546,Z546⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨(R u108 Z2288 108),(R Z6732 u74 74),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3519,Z7637,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),Z4739,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),(R Z5462 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R Z6889 u74 74),Z2613,Z2613⟩,Z3760⟩⟩,⟨⟨⟨Z189,(R Z4068 u93 93),Z189,Z189⟩,⟨(R u84 Z945 84),Z4954,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1816,Z5630,Z1816,Z1816⟩,⟨(R u121 Z2955 121),Z7174,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4315 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R (R Z5228 u93 93) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z5744 u102 102),Z2042,Z2042⟩,⟨Z3357,(R Z7409 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4531 u102 102),Z599,Z599⟩,⟨(R Z1363 u28 28),Z5361,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6772,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩,⟨⟨Z776,(R Z4792 u112 112),Z776,Z776⟩,⟨(R u127 Z1597 127),Z5494,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2663 u116 116),Z6918,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),Z4843,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,(R (R Z5537 u93 93) u102 102),Z1650,Z1650⟩,⟨Z2764,Z6975,Z2764,Z2764⟩⟩,⟨⟨(R Z295 u102 102),(R Z4200 u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4986,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R u121 Z3060 121),(R Z7225 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,(R Z4371 u93 93),Z452,Z452⟩,⟨Z1202,(R Z5262 u102 102),Z1202,Z1202⟩,⟨(R u57 Z2097 57),Z5828,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3425,Z7505,Z3425,Z3425⟩⟩,⟨⟨(R u46 Z659 46),Z4636,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1392,Z5409,Z1392,Z1392⟩,⟨(R u46 Z2469 46),Z6832,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3645,Z7818,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z4874,Z882,Z882⟩,⟨(R u65 Z1701 65),(R (R Z5570 u93 93) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2838,(R Z7046 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),Z4254,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1074 u93 93),Z5021,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1928,Z5698,Z1928,Z1928⟩,⟨(R u127 (R (R Z3259 u119 119) u125 125) 127),Z7273,(R u127 (R (R Z3259 u119 119) u125 125) 127),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩,⟨⟨Z519,(R Z4412 u93 93),Z519,Z519⟩,⟨Z1228,(R Z5293 u112 112),Z1228,Z1228⟩,⟨(R u108 Z2225 108),Z5860,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3472,(R Z7590 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R Z4668 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1437 84),Z5448,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2551 121),Z6869,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨Z1790,(R Z5602 u102 102),Z1790,Z1790⟩,⟨(R (R Z2925 u116 116) u119 119),(R Z7083 u74 74),(R (R Z2925 u116 116) u119 119),(R (R Z2925 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4287 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5197 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5729 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,Z7320,Z3325,Z3325⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨Z1315,(R (R Z5333 u93 93) u112 112),Z1315,Z1315⟩,⟨Z2310,(R Z6741 u74 74),Z2310,Z2310⟩,⟨Z3528,(R Z7645 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z748 71),Z4746,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2625,(R Z6894 u74 74),Z2625,Z2625⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4078 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z4959 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z5635 u112 112),Z1825,Z1825⟩,⟨Z3018,Z7189,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2048,(R Z5750 u102 102),Z2048,Z2048⟩,⟨Z3375,(R Z7432 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4538 u102 102),Z620,Z620⟩,⟨Z1368,(R Z5367 u102 102),Z1368,Z1368⟩,⟨Z2406,Z6781,Z2406,Z2406⟩,⟨Z3579,(R Z7736 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z780,(R Z4806 u112 112),Z780,Z780⟩,⟨Z1614,(R Z5513 u93 93),Z1614,Z1614⟩,⟨Z2668,Z6925,Z2668,Z2668⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35912 ok35912)
