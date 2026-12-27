import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s42205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 8781587012478017601562) (lf 57349)) (node (lf 14966579355) (lf 1035953265466703883) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 1035927978309894198) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 134703731900490) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10268844169) (lf 3260753) (lf 891802892078989348) (lf 10268844169)) (node (lf 56628540203047) (lf 918817895323631640) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 1026943867054456896) (lf 1630403) (lf 1630403)) (node (lf 135805189808295) (lf 7010483398720960593928) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 3359103) (lf 1071953475720249392) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 9150503889449974857772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730831) (lf 8855473108646722584676) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107185) (lf 7010501415318493364236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573015638421454856) (lf 1116992772206690358) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1098979476296204436) (lf 8412670159695316156468) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14161600663) (lf 134700241453078) (lf 14161600663) (lf 14161600663)) (node (lf 69826438225983) (lf 6493974572352735019030) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597573) (lf 3211569) (lf 7453250305681208459296) (lf 1597573)) (node (lf 10805829785) (lf 774702703086764056) (lf 10805829785) (lf 10805829785)) (node (lf 35738356162593) (lf 8486421110491804434490) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005126304) (lf 1103512763743715396) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11610988677) (lf 3473755) (lf 999900283486847014) (lf 11610988677)) (node (lf 11208532105) (lf 8855473066865280729112) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 8486457149184428113996) (lf 1663051) (lf 1663051)) (node (lf 15906660555) (lf 828755799051681800) (lf 15906660555) (lf 15906660555))) (node (node (lf 29138736029715) (lf 1035911486239457304) (lf 1071965575314260038) (lf 29138736029715)) (node (lf 16040468655) (lf 1008900882987483180) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 1103473177297993736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811059) (lf 936849886958714892) (lf 811059) (lf 811059))) (node (node (lf 828750302635262088) (lf 116557292929088) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802102669479) (lf 8855464075059188760628) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549291054346960920) (lf 1103496268653133856) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3350935) (lf 6494019608349008805910) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 7674701306558673305632) (lf 2483200005)) (node (lf 12013838499) (lf 8412526029114077249560) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1008908579568877626) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 134706147213400) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 3457381) (lf 1071957877793341482) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 810742499382820908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 101164197412872) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925125) (lf 1116987274648551468) (lf 999903577189843006) (lf 12147925125)) (node (lf 11216124835161333661712) (lf 8264961099116549947444) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8855446076609906966672) (lf 1103475376589717516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007253) (lf 675621313871790100) (lf 2007253) (lf 2007253))) (node (node (lf 10805797013) (lf 981896874993221643) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297269) (lf 8855274924974350483510) (lf 136901614297269) (lf 136901614297269)) (node (lf 999920078253801626) (lf 134701181108260) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 855766398478565398) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3211591) (lf 7231889378995314442276) (lf 319495)) (node (lf 99517413499043) (lf 8486340027006813945880) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369609413) (lf 1080976068271767616) (lf 15369609413) (lf 15369609413)) (node (lf 57731273482279) (lf 6124994647185017716744) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 2214731785) (lf 3441009) (lf 999900284157935664) (lf 2214731785)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150666041026793046100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332299202606) (lf 7231790286609372577804) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546515) (lf 1116991672695062580) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 918833285130879028) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 1103486372243030036) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264484952) (lf 101165002719252) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214846491) (lf 1026940568519524363) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 8486421108292781178934) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701855) (lf 134701583630378) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 7674584209669826576410) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3309861) (lf 6493992592248802672672) (lf 548869)) (node (lf 8191210140627843104918) (lf 125352782102539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 918836583665762362) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 16443179112) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 221195) (lf 3391829) (lf 90166933520420) (lf 221195)) (node (lf 10847144912193109417990) (lf 8855392002071987912728) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503777987) (lf 123153758814272) (lf 15503777987) (lf 15503777987)) (node (lf 1108012517094375590) (lf 720650714149552136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812127763) (lf 3473791) (lf 104465953390654) (lf 1812127763)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 1080989263351119972) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 828755799320117260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094462613) (lf 102258876825611) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 954862085505450036) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577519767) (lf 1103478676064174106) (lf 16577519767) (lf 16577519767)) (node (lf 17249018097) (lf 720658410730946582) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335443) (lf 3326257) (lf 7010555469509138186272) (lf 1335443)) (node (lf 15100813465) (lf 8412490000317058220056) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 8043735281518988918842) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1103503967784779846) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828891648401540) (lf 3244383) (lf 91266445148198) (lf 918828891648401540)) (node (lf 12416589989) (lf 1116976278928293912) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 8486484170782192386124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 7674611221371986198536) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801122309) (lf 83571944439832) (lf 114361558040656) (lf 46732801122309)) (node (lf 12819226791) (lf 1026915281496997932) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1103486371437723656) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007267) (lf 855760900920426508) (lf 2007267) (lf 2007267))) (node (node (lf 10404369013426299748362) (lf 123151745286151) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 100617327796375) (lf 9150620987438333214772) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 1103512761327796256) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 7674611229068567592982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3309887) (lf 8781505950983259668512) (lf 10000343173)) (node (lf 15235080355) (lf 810731504266543128) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 1026922978078392378) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 6051162634893771505672) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1302663) (lf 3424615) (lf 882798991359115306) (lf 1302663)) (node (lf 102816082665643) (lf 7822239236948668891180) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 8412724220483030745172) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906480301) (lf 936823495189987336) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 837768490630152203) (lf 999906875724726340) (lf 1237015)) (node (lf 11879686289) (lf 9150404814656219037748) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 1103490769752735756) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 720657311219318804) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832328853) (lf 1035940071326973963) (lf 14832328853) (lf 14832328853)) (node (lf 16711622837) (lf 954863182198341686) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 1103486373450989606) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 8781541974282720559126) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3342663) (lf 7010555471708161441828) (lf 1368199)) (node (lf 11611185285) (lf 954846689523925016) (lf 11611185285) (lf 11611185285)) (node (lf 15369543813) (lf 1008922871206674496) (lf 15369543813) (lf 15369543813)) (node (lf 61029808365607) (lf 7010438362724686807048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5436088337) (lf 3391859) (lf 7674701315354766327856) (lf 5436088337)) (node (lf 26941055082509) (lf 981879282807078956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1026940570264436826) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 666609716570521612) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 837769595309211702) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 1026919677798383668) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522515988) (lf 134700107235348) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 141303956299961) (lf 8781505944386189901844) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 1080983764853276683) (lf 2080595991) (lf 2080595991)) (node (lf 532539) (lf 9150539923744552026166) (lf 532539) (lf 532539)) (node (lf 12913288357932668928030) (lf 1103486374122078256) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408153) (lf 8191120065332397817882) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 7453223284083444187168) (lf 548875)) (node (lf 35736342700049) (lf 1117019159478976523) (lf 35736342700049) (lf 35736342700049)) (node (lf 860289795624386718) (lf 1026922976333267002) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345490641) (lf 1103496270666399806) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887652990688889487364) (lf 3178841) (lf 828759099599880230) (lf 9887652990688889487364)) (node (lf 15503515811) (lf 8486511163792654336024) (lf 15503515811) (lf 15503515811)) (node (lf 14027382921) (lf 125352782102592) (lf 14027382921) (lf 14027382921)) (node (lf 66527500755045) (lf 7010501413119470108680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 126452897726475) (lf 909834889216999492) (lf 14161191059)) (node (lf 4228243499) (lf 8412697176895033917484) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412365) (lf 1117019159881777254) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 765688909446594572) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520954912905) (lf 1026922976333217803) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512780695877238806) (lf 9150566944242804670516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135254024700054) (lf 1103472079396962336) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162371) (lf 7010501420816051503126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3473717) (lf 792721501253402656) (lf 1089541)) (node (lf 1335331) (lf 774702707247513624) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 8855392020763685584954) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 134703731245130) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3375457) (lf 7674638261661448142890) (lf 647185)) (node (lf 828759099600830600) (lf 7527082324569524437036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698520779) (lf 8855446073854818779212) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 7231916385199915925512) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10268876947) (lf 94562295316491) (lf 122058139566174) (lf 10268876947)) (node (lf 35737416622125) (lf 9150666019036560490540) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 1103496267042521096) (lf 16174948557) (lf 16174948557)) (node (lf 2023635) (lf 936825694213242892) (lf 2023635) (lf 2023635))) (node (node (lf 14698143899) (lf 126452897726528) (lf 14698143899) (lf 14698143899)) (node (lf 7010591510958326464662) (lf 1116991672091082804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224209946) (lf 134702523777060) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227913) (lf 7453277321781414592534) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 909815091565248544) (lf 11074117765)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 9150666026733141884986) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695903) (lf 3342697) (lf 8191291210914331230250) (lf 1695903)) (node (lf 12550774955) (lf 819749698637578284) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 1008922873220038740) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256524826167014998022) (lf 954862082686615563) (lf 1071965570348023878) (lf 10256524826167014998022)) (node (lf 1080961229026328720) (lf 7822257255745224917044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 134699570495500) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7010510426915794632724) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 1035944471588290644) (lf 14832377997) (lf 14832377997)) (node (lf 1531963) (lf 1035927976698970166) (lf 1531963) (lf 1531963)) (node (lf 1843421) (lf 1103496269055787046) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 1071939182068957206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 792723700276658212) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1035911484024553496) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1117009263874179136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 675614717875765256) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3424633) (lf 891809489148756016) (lf 11879456909)) (node (lf 97318390292621) (lf 1080958476085624876) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8855464099248444571744) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913489) (lf 6051207673089068548108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768329) (lf 918834384642424839) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 98964502741044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1103469879702585366) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200461496) (lf 81370840498196) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 532525) (lf 9150593966940080570422) (lf 532525) (lf 532525)) (node (lf 123710025195679) (lf 1103496269726875696) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 855785094605422618) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 747685504979615776) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 1117024658043895920) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 105015575691422) (lf 102263037624378) (lf 105015575691422) (lf 105015575691422)) (node (lf 141302345375905) (lf 1103512763341062206) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112709673787525) (lf 3342681) (lf 891813892429758502) (lf 112709673787525)) (node (lf 127005875298467) (lf 8486529178191163850776) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362498449544) (lf 1117024657037197376) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621361844068098150) (lf 738665111585325064) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 12013756563) (lf 83567178874887) (lf 1071964475802632260) (lf 12013756563)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418129) (lf 1103464381204840456) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 8781442889593360089100) (lf 974947) (lf 974947))) (node (node (lf 720660063086346376) (lf 102263642112058) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015777091751) (lf 8855446060660679245876) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1103486373048336416) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 738672808166719510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 999900283084193824) (lf 4630585349)) (node (lf 3422871587) (lf 7527082313574408159256) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 134704133898320) (lf 1892579) (lf 1892579))) (node (node (lf 385055) (lf 3514795) (lf 936849888971980842) (lf 385055)) (node (lf 101166882275464) (lf 8412526040109193527340) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698504387) (lf 8855464088253328293964) (lf 14698504387) (lf 14698504387)) (node (lf 1941733) (lf 855785093397463048) (lf 1941733) (lf 1941733))) (node (node (lf 117110136283283) (lf 981879282806915083) (lf 909831584239665214) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 819754092523339828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16175079633) (lf 1103512759717183496) (lf 16175079633) (lf 16175079633)) (node (lf 1728691) (lf 1071933684510949388) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 136348502523968) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651826838) (lf 8043618185729653817398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1103492970386636836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 855785094336987158) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 1071944679627227168) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 7822257240352062128152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369543875) (lf 981896874993221696) (lf 15369543875) (lf 15369543875)) (node (lf 1099004218327990436) (lf 666607517547266056) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1140957193) (lf 3309935) (lf 855785096081817648) (lf 1140957193)) (node (lf 837765199746654370) (lf 8264979109117012951084) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724033677) (lf 1026937271729553492) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 1026919677798285323) (lf 1071967769371279434) (lf 10268893331)) (node (lf 12282405043) (lf 8486340042399976734772) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 765693306419363860) (lf 2023655) (lf 2023655))) (node (node (lf 120957017735308) (lf 1117009264881107028) (lf 120957017735308) (lf 120957017735308)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1103512761730449446) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7453205266386399789082) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10268778629) (lf 3457357) (lf 7453340379872779288612) (lf 10268778629)) (node (lf 125906229436549) (lf 8412634115505134338072) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558381068294) (lf 1035947767908483136) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 127008828350631) (lf 7674539163777948139528) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 3539321) (lf 936845485422542896) (lf 14026940553)) (node (lf 130304007577741) (lf 8043699245025388494892) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 9150621011627589025888) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792662138960) (lf 6272586616372495335436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48930482233365) (lf 1008906381149601846) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973625493) (lf 9150503893848021368884) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 134702523662358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 7010456384819777716246) (lf 2007277) (lf 2007277))) (node (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 9150611981338590085174) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1103512762401538096) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 8191210137324945391642) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 84669375381530) (lf 90117)) (node (lf 12819095703) (lf 1080989263955099748) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 9150666024534118629430) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 134704134553680) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187977) (lf 3293521) (lf 909817290588504100) (lf 1187977)) (node (lf 10846928735012479320070) (lf 8265096191712208519192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777987) (lf 1035951066443415616) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 7231844327605877866504) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 3383707) (lf 891817192172601406) (lf 1204243)) (node (lf 1062946280693858444) (lf 918828890439909420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 141303419363537) (lf 738667310608580620) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10330573015638421438472) (lf 100064618856502) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1499191) (lf 8486457135990288580660) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 1103503964563554326) (lf 16577716423) (lf 16577716423)) (node (lf 1720444884563640414) (lf 828750302432985110) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204359) (lf 3244337) (lf 765699903489130528) (lf 1204359)) (node (lf 15100813471) (lf 7822194189957278826520) (lf 15100813471) (lf 15100813471)) (node (lf 4362477601) (lf 8855355991966666555450) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564843680) (lf 1103492972668338246) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 13758472325) (lf 3490139) (lf 101166210678822) (lf 13758472325)) (node (lf 12416589991) (lf 9150620972045170425880) (lf 12416589991) (lf 12416589991)) (node (lf 50033081294923) (lf 8855392030659290234956) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906463915) (lf 7010528434717234380808) (lf 15906463915) (lf 15906463915))) (node (node (lf 46732801122323) (lf 1035911484024225803) (lf 936859785516154954) (lf 46732801122323)) (node (lf 11745452199) (lf 8486529189186280128556) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078755344) (lf 1103475376321282056) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 679987) (lf 101164465717260) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 116553870213131) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 9150611980239078457396) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248486494232) (lf 134700912541728) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3449251) (lf 7010528442413815775254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 855771896036704288) (lf 4630683653)) (node (lf 15235063971) (lf 8486313005409049673752) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8486529196882861523002) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 134705073422430) (lf 1876069) (lf 1876069))) (node (node (lf 1302673) (lf 3506533) (lf 7231979454286396899370) (lf 1302673)) (node (lf 10994466657705893576714) (lf 6863008545114027376684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 855758701897170952) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295408773) (lf 94566456066059) (lf 104460584681534) (lf 14295408773)) (node (lf 11879702701) (lf 8412535051706494795828) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1103478675124649996) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 675621314945531924) (lf 2007221) (lf 2007221))) (node (node (lf 10805797005) (lf 1008918473160097803) (lf 10805797005) (lf 10805797005)) (node (lf 12416639129) (lf 9150422830154240180278) (lf 12416639129) (lf 12416639129)) (node (lf 990912328639266970) (lf 1103512761596231716) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3227975) (lf 7453250307880231714852) (lf 581639)) (node (lf 125905692565667) (lf 9150422813661565763608) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931077) (lf 1117004865827602496) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616135) (lf 6272568599774962565128) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288473609) (lf 3457393) (lf 101166881767472) (lf 3288473609)) (node (lf 24741897609229) (lf 837764097147093036) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1117009264277127252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 1116991671687872523) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 954862082686713908) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 1103489670777962516) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161192) (lf 855765298966937620) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214846487) (lf 1035947770123173978) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 8265096208204882935862) (lf 104466155389082) (lf 104466155389082)) (node (lf 12913288357932669026382) (lf 134701583761450) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3293463) (lf 828753601236353050) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 828752502127362080) (lf 155655)) (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 954865381221597242) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 134706147819630) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 352267) (lf 3424597) (lf 1071946878650351652) (lf 352267)) (node (lf 88859811120685952352403462) (lf 9150539907251877609496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 1035953265466703936) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 6272631650169745866760) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3506559) (lf 999903583229689918) (lf 10134659219)) (node (lf 4228259887) (lf 8855392013067104190508) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 1117018060370149476) (lf 16040714439) (lf 16040714439)) (node (lf 141303419117745) (lf 7010528436916257636364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88520954929289) (lf 918836583665713163) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579116744491030) (lf 8412697181293080428596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135254830104774) (lf 1103486372645683226) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249018081) (lf 6272631657866327261206) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3375413) (lf 7231916398394055458848) (lf 1597587)) (node (lf 15100813457) (lf 8486276976612030644248) (lf 15100813457) (lf 15100813457)) (node (lf 5033730115) (lf 8265096210403906191418) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 134703462809670) (lf 6778806339) (lf 6778806339))) (node (node (lf 139275) (lf 3277151) (lf 1071947978161979430) (lf 139275)) (node (lf 11879620745) (lf 6715425585324827770924) (lf 11879620745) (lf 11879620745)) (node (lf 13893214411) (lf 8855419052257054507084) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 765686709349597192) (lf 15235375275) (lf 15235375275))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 114361558171728) (lf 10182836929063844724740)) (node (lf 16040452263) (lf 8855473077860397006892) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1103489669972656136) (lf 15101206735) (lf 15101206735)) (node (lf 2007251) (lf 882782498684698636) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 123154362794048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 1035926878798266420) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 765694405930991638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 7453367399271520305184) (lf 11074084997)) (node (lf 12013887651) (lf 6863008534118911098904) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150469) (lf 8855473085556978401338) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134550210374361710628) (lf 6272523563778688778248) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433735) (lf 3457383) (lf 891806190613872682) (lf 1433735)) (node (lf 11745468587) (lf 8264961094718503436332) (lf 11745468587) (lf 11745468587)) (node (lf 1495237412451287052) (lf 8486511196778003169364) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 74773770731528) (lf 1957999) (lf 1957999))) (node (node (lf 30238247673875) (lf 98960341893131) (lf 1071964470836396100) (lf 30238247673875)) (node (lf 16174686381) (lf 819754096684089396) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 1103492968776024076) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832328845) (lf 112158642372619) (lf 14832328845) (lf 14832328845)) (node (lf 136901614280857) (lf 981884780365217846) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810651) (lf 1103489671985922086) (lf 1810651) (lf 1810651)) (node (lf 3260687) (lf 909809594007109654) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3162443) (lf 7231916400593078714404) (lf 1630343)) (node (lf 15369347237) (lf 981868287690801176) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 1026937269984591936) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780423) (lf 7453160220494521352200) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 5436219409) (lf 3252619) (lf 855780692129726512) (lf 5436219409)) (node (lf 3288702989) (lf 1008900880973955116) (lf 3288702989) (lf 3288702989)) (node (lf 6376005711) (lf 8855473103149164445786) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 8191020978444014092300) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619768341) (lf 837769590141796363) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 1035926877187342388) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1103503964429336596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140754200477940) (lf 7674755343157132083220) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 4228112411) (lf 119855223881739) (lf 4228112411) (lf 4228112411)) (node (lf 483381) (lf 954863185017077814) (lf 483381) (lf 483381)) (node (lf 12913288357382577569822) (lf 1103489672657010736) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490073) (lf 828759098794573850) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 738678305724858400) (lf 286739)) (node (lf 53328528744465) (lf 126452897923174) (lf 53328528744465) (lf 53328528744465)) (node (lf 105015844192430) (lf 1035930175722225722) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025113761) (lf 134702925807678) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887797105876965343236) (lf 3227993) (lf 8781442903887011250214) (lf 9887797105876965343236)) (node (lf 12282355879) (lf 8855446045267516456984) (lf 12282355879) (lf 12282355879)) (node (lf 14027366537) (lf 1080990361923141696) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 7231862342004387381256) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403111059) (lf 810731504870522904) (lf 936856486981271620) (lf 10403111059)) (node (lf 7449468971) (lf 8486484153190006341676) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192783) (lf 1117024657439916144) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107209818288) (lf 7010555458514021908492) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715631349909) (lf 1035930175722176523) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544503480342) (lf 981883683269722164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135254830006422) (lf 1103473178908606496) (lf 135254830006422) (lf 135254830006422)) (node (lf 3187075) (lf 7231862349700968775702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3506485) (lf 882806692772347936) (lf 872488965)) (node (lf 2617548835) (lf 6715425574329711493144) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9150539925943575281722) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1103512764146368586) (lf 1876195) (lf 1876195))) (node (node (lf 253963) (lf 3408225) (lf 792726998811541546) (lf 253963)) (node (lf 101166882275492) (lf 7822230229749414133804) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416439491) (lf 9150593979034708475980) (lf 120410416439491) (lf 120410416439491)) (node (lf 129757540335786) (lf 7453277314084833198088) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 99516071190675) (lf 918828887084204043) (lf 1071978769453793374) (lf 99516071190675)) (node (lf 62126769446959) (lf 1080958477025542188) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432081) (lf 134699301928968) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 8781587004781436207116) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 126450682822667) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 837769590544482358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 1103486373316771876) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 936836689329520672) (lf 13221601413)) (node (lf 55528894275619) (lf 9150404799263056248856) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565911115702276) (lf 1080966173606936634) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 130307497435301) (lf 5903624711100845686792) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695919) (lf 3162479) (lf 999892582073565226) (lf 1695919)) (node (lf 11745452195) (lf 837764092986343468) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 8486529211176512684116) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 5903624713299868942348) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256632912558071889926) (lf 981883680853491723) (lf 936859779073704010) (lf 10256632912558071889926)) (node (lf 1466419) (lf 8043618184630142189620) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1103464382010146836) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 747678907909849108) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832279693) (lf 1035944469373550603) (lf 14832279693) (lf 14832279693)) (node (lf 34638576050203) (lf 1080963973643763766) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 134701315194918) (lf 14832804045) (lf 14832804045)) (node (lf 3195157) (lf 6051252716781923729434) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188959098322862084) (lf 3375437) (lf 855785095276511268) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 1080947480969347096) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 116556688949312) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 5903651732698609958920) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940557) (lf 3449251) (lf 8781541988576371720240) (lf 14026940557)) (node (lf 95119232770189) (lf 1116987273641459756) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 9150612004428334268512) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913457) (lf 6493929530858903093260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48930482233367) (lf 918834384642424843) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973740197) (lf 8043699249423435006004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364932) (lf 1103472078725873686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105589) (lf 1071938082557329428) (lf 2105589) (lf 2105589))) (node (node (lf 6375858207) (lf 1035951066443415563) (lf 6375858207) (lf 6375858207)) (node (lf 434221) (lf 1008906380545622070) (lf 434221) (lf 434221)) (node (lf 15101321423) (lf 134701986283568) (lf 15101321423) (lf 15101321423)) (node (lf 3244315) (lf 891813891624452122) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 747685506053357600) (lf 1106053)) (node (lf 10625756950164884619280) (lf 131949851967499) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 860289795624386718) (lf 7822338323837052616762) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564942032) (lf 134703328460868) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11611021453) (lf 3359067) (lf 909828290939273254) (lf 11611021453)) (node (lf 8486322024707295297670) (lf 8855464059666025971736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13289160840) (lf 131949851967552) (lf 13289160840) (lf 13289160840)) (node (lf 1621361844068098148) (lf 828753600028393480) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 14161240211) (lf 83571943931928) (lf 108863999901766) (lf 14161240211)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 1103466580228128776) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 855785093665898508) (lf 974931) (lf 974931))) (node (node (lf 828750302635278484) (lf 102263037575179) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015777091735) (lf 9150593965840568942644) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865689) (lf 1103489671583268896) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 101165808025632) (lf 1409392645)) (node (lf 6644097059) (lf 7822230218754297856024) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1103512764549021776) (lf 15504007363) (lf 15504007363))) (node (node (lf 647199) (lf 3375461) (lf 101166478983210) (lf 647199)) (node (lf 101166882259080) (lf 8486313016404165951532) (lf 101166882259080) (lf 101166882259080)) (node (lf 981897982156300482) (lf 9150611993433217990732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941709) (lf 936849886690279432) (lf 1941709) (lf 1941709))) (node (node (lf 10268876933) (lf 1008900883591462956) (lf 936853182003937342) (lf 10268876933)) (node (lf 11216124835161333678124) (lf 7527091336166825705524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101206673) (lf 1103463281961631756) (lf 15101206673) (lf 15101206673)) (node (lf 1108019663920054450) (lf 5903633724897170210836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073901723) (lf 136347495432203) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 8264979114614571089974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1103496268921569316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 101165136805910) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3260741) (lf 828753601907441700) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 8043618169236979400728) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 1008918473160097856) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 666607518621007880) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3342703) (lf 882806693846089776) (lf 2214731789)) (node (lf 1417261) (lf 8412553061706957799468) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 8855473099850629562452) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584177088541540398) (lf 6493920523659648335884) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 100615985504407) (lf 1035926879402246196) (lf 114356189331536) (lf 100615985504407)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1103475377126588436) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 792714904183635988) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 1117009263874179083) (lf 120956615032972) (lf 120956615032972)) (node (lf 105015911211163) (lf 8043699250522946633782) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 1103478677137915946) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10268778629) (lf 3178833) (lf 7674701308757696561188) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 8486421091800106762264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229558850871302) (lf 1080983764853276736) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 135805726941383) (lf 6051252706886319079432) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 3187075) (lf 8191291214212866113584) (lf 11879587985)) (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1035951068054077536) (lf 14027448523) (lf 14027448523)) (node (lf 1657386792662138928) (lf 693631314334793740) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945329673) (lf 1026920777309929483) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296319140) (lf 918833288486420532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098999269653250196) (lf 1103486372377247766) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 8191048005539336503318) (lf 2007261) (lf 2007261))) (node (node (lf 14966595743) (lf 1117015860944044043) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956091) (lf 1026920779055136822) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 134702926594110) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178785) (lf 7674755346455666966554) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1071941381092212762) (lf 155653)) (node (lf 14966579351) (lf 1117018060974129252) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672815) (lf 1080963974583681078) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 16443179096) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1253513) (lf 3342673) (lf 936838888352776228) (lf 1253513)) (node (lf 10847144907794593103878) (lf 8412670144302153367576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695943) (lf 1080987063388209216) (lf 1695943) (lf 1695943)) (node (lf 1108016365720846502) (lf 7453205256490795139080) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3408255) (lf 909831590682116158) (lf 1543675923)) (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1035953267077333092) (lf 14966972619) (lf 14966972619)) (node (lf 141303419363505) (lf 828753600296828940) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929301) (lf 102258876825607) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680295) (lf 8855392017465150701620) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966907031) (lf 134700241584150) (lf 14966907031) (lf 14966907031)) (node (lf 1720444884563640382) (lf 7010483406417541988374) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335431) (lf 3260721) (lf 765699904562872352) (lf 1335431)) (node (lf 123705863954585) (lf 8043555118842196099096) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441187619047604256) (lf 9150503897146556252218) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214430625952) (lf 1103496271203270726) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112711552835717) (lf 3162463) (lf 1071957877524906022) (lf 112711552835717)) (node (lf 11879637129) (lf 1035911485635477528) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 9150539935839179931724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 7231889363602151653384) (lf 16040878283) (lf 16040878283))) (node (node (lf 29138736029701) (lf 1080947482513244184) (lf 111063023157322) (lf 29138736029701)) (node (lf 12819226795) (lf 8855464070661142249516) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 1103478674856214536) (lf 14027448525) (lf 14027448525)) (node (lf 1666396739890462770) (lf 101164465848332) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10404224882845061103626) (lf 119852807749639) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015642841255) (lf 1026919679543509044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248956297240) (lf 1103503965234642976) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3482023) (lf 7231889371298733047830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 8191210140623480274976) (lf 4630814725)) (node (lf 11476983971) (lf 8855247886883911794712) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8855464078357723643962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 134706147213416) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 3359079) (lf 7674701312056231444522) (lf 1433745)) (node (lf 10994520702001000833034) (lf 819749694476828716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 1117004866230616140) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 7453367386077380771848) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295670933) (lf 819754097288069172) (lf 1071961172301512766) (lf 14295670933)) (node (lf 132503030849709) (lf 8486322028001467220020) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 7010483405318030360596) (lf 2023543) (lf 2023543))) (node (node (lf 14832378011) (lf 1026932871938015243) (lf 14832378011) (lf 14832378011)) (node (lf 16711622839) (lf 837769594705231926) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1103478676869480486) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 891795195497594902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3260743) (lf 7674611236765148987428) (lf 1122439)) (node (lf 125906229436579) (lf 837753102030815256) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674949) (lf 112158642372672) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616103) (lf 6493929528659879837704) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5435957257) (lf 3482023) (lf 1071957878195994672) (lf 5435957257)) (node (lf 3020251149) (lf 918828887084367916) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282224791) (lf 98965107228724) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 981883680853590068) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1103490770289606676) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 8191210134026410508308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 8412670160794827784246) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393756454942) (lf 1103512761998884906) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 7674611231267590848538) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 7010501426313609642016) (lf 155659)) (node (lf 53328528793625) (lf 1080990361923141643) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911309487) (lf 981886979388473402) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 1103489673596534846) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 614411) (lf 3490133) (lf 828755801064947750) (lf 614411)) (node (lf 11745419427) (lf 954846692342661144) (lf 11745419427) (lf 11745419427)) (node (lf 14027382981) (lf 1080989262411497536) (lf 14027382981) (lf 14027382981)) (node (lf 9076870067985174806694) (lf 6493992579054663139336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3539327) (lf 104465953521726) (lf 10403094675)) (node (lf 7449485359) (lf 9150539918246993887276) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150666050922397696102) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837136) (lf 7674611223571009454092) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 101715631349911) (lf 954865381221548043) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578662) (lf 8486484157588052852788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122059885166742) (lf 134700509888538) (lf 122059885166742) (lf 122059885166742)) (node (lf 17248952545) (lf 6493992586751244533782) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597603) (lf 3391797) (lf 7453277327278972731424) (lf 1597603)) (node (lf 123705863905425) (lf 8855211858086892765208) (lf 123705863905425) (lf 123705863905425)) (node (lf 5570601027) (lf 8412670162993851039802) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 1103512763877933126) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 3318163) (lf 828759099868315690) (lf 253969)) (node (lf 12416491657) (lf 6862999537914772619308) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 981896877409255500) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248842) (lf 765686710423339016) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10182981044251920580612) (lf 810742494416699403) (lf 12348883032) (lf 10182981044251920580612)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1103490769484300296) (lf 16174948559) (lf 16174948559)) (node (lf 2007219) (lf 891789697939456012) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 123151745286155) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322663) (lf 9150666023434607001652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 1103475378200330276) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178761) (lf 8191120063133374562326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 891800693055733792) (lf 13221568645)) (node (lf 15235113123) (lf 819738699360550936) (lf 15235113123) (lf 15235113123)) (node (lf 11953868503918561476612) (lf 9150620990736868098106) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1603336999258325028) (lf 6493884492663606050824) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695879) (lf 3228009) (lf 909820589123387434) (lf 1695879)) (node (lf 102815948431523) (lf 8486322023603420708908) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 8855446078252865290324) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 1071931485487562760) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 30238650343447) (lf 918833285130780683) (lf 909835982286176326) (lf 30238650343447)) (node (lf 132503030833297) (lf 837768491032854580) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1103496267310956556) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 7010501419716539875348) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 1026937269984591879) (lf 10805747853) (lf 10805747853)) (node (lf 16711622809) (lf 1008906378532094006) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 1103490771497566246) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 936831191771381782) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3195211) (lf 7453277329477995986980) (lf 1122313)) (node (lf 12148056197) (lf 1008889885857677336) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 1035944469373550656) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 7674521149379438624776) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3375481) (lf 855780693203468336) (lf 9731940489)) (node (lf 3020201997) (lf 1026915279751872556) (lf 3020201997) (lf 3020201997)) (node (lf 7449747535) (lf 1035947769519194202) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317645164718) (lf 666609717644263436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 13745439023113) (lf 100064618348598) (lf 13745439023113) (lf 13745439023113)) (node (lf 29140480991253) (lf 1080962874132135988) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522401300) (lf 134700107366420) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1153058410315284664) (lf 909808494495481876) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596059) (lf 1026943867054456839) (lf 6375596059) (lf 6375596059)) (node (lf 483373) (lf 8412724203990356328502) (lf 483373) (lf 483373)) (node (lf 15101321435) (lf 1103490772168654896) (lf 15101321435) (lf 15101321435)) (node (lf 3522841) (lf 7674638252865355120666) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 828753601639006240) (lf 548883)) (node (lf 53330676293657) (lf 126452293746699) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015844192414) (lf 1080966172667019322) (lf 105015844192414) (lf 105015844192414)) (node (lf 141302345490593) (lf 1103503967247908926) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 855785095410728998) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 13960265924) (lf 1117019159478976576) (lf 13960265924) (lf 13960265924)) (node (lf 66528037642341) (lf 7453223270889304653832) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 819738704125280280) (lf 999906881764573252) (lf 12013723795)) (node (lf 4228243495) (lf 8855419034664868462636) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 1103458883646619656) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731607728) (lf 7674638245168773726220) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 101715094446217) (lf 1080966172666970123) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 8412724202890844700724) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568218308758) (lf 1103478676466827296) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195139) (lf 7453223278585886048278) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 891813892027105312) (lf 1409359877)) (node (lf 2885984291) (lf 6862999526919656341528) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 954865384040333370) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 134704133767248) (lf 15369789635) (lf 15369789635))) (node (node (lf 385035) (lf 3440993) (lf 855785095679164458) (lf 385035)) (node (lf 96768164659336) (lf 8043591158634331406380) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893198019) (lf 1008918475173527628) (lf 13893198019) (lf 13893198019)) (node (lf 130857051963562) (lf 792708307113869320) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12147925139) (lf 954857688062918700) (lf 882809986475393086) (lf 12147925139)) (node (lf 62126769446957) (lf 1116987274044571692) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 1103503963624030216) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 76972793987084) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 131950455947328) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 7527109351664846848054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 1103489671851704356) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 792716003695263766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 87967910264864) (lf 11074183301)) (node (lf 55528894341157) (lf 819738703521300504) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 1116994970625966138) (lf 13758931139) (lf 13758931139)) (node (lf 1099008066820260036) (lf 828743704423596040) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 927837191354318982) (lf 3244399) (lf 93465468403754) (lf 927837191354318982)) (node (lf 12550791339) (lf 7527109346167288709164) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 8855464092651374805076) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 6051198665889813790732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856673923078) (lf 1008905281637974068) (lf 999910174259609674) (lf 10256632915856673923078)) (node (lf 3691421747) (lf 8264979113515059462196) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 1103469879568367636) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 828755799856988180) (lf 2040055) (lf 2040055))) (node (node (lf 87971266199692) (lf 1080980467862077524) (lf 87971266199692) (lf 87971266199692)) (node (lf 11584834533905444192282) (lf 1116992771199598646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810645) (lf 1103503965637296166) (lf 1810645) (lf 1810645)) (node (lf 3227925) (lf 6272613645666841002010) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1188963496369373188) (lf 3391821) (lf 101166076330020) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 1116976278525181976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468216364241534982) (lf 1008926169741606976) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407143526599) (lf 6051225685288554807304) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 3473785) (lf 7674755358550294872112) (lf 10805715081)) (node (lf 130303739125901) (lf 94566456229932) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1026943868799320160) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 828744804203675660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346057) (lf 954863185621057590) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973740181) (lf 8265060178308352278580) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364884) (lf 1103473178237517846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105581) (lf 1071938082557460500) (lf 2105581) (lf 2105581))) (node (node (lf 10805829787) (lf 1080987064931844192) (lf 10805829787) (lf 10805829787)) (node (lf 1423172670513905708) (lf 8486529194683838267446) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 15101321375) (lf 1103503966308384816) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 101165405372442) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 828755800662294560) (lf 1204357)) (node (lf 10625756967207516225552) (lf 136348502573176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 8043699252721969889338) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714698912) (lf 1103503967650562116) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13758505101) (lf 3391835) (lf 936849888703545382) (lf 13758505101)) (node (lf 11879637157) (lf 9150611964845915668504) (lf 11879637157) (lf 11879637157)) (node (lf 13960265864) (lf 136347898544192) (lf 13960265864) (lf 13960265864)) (node (lf 16040960203) (lf 747672310840082440) (lf 16040960203) (lf 16040960203))) (node (node (lf 7748434236364146507923) (lf 954846692946640920) (lf 999907981276201030) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 8855446056262632734764) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 1103469878763061256) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 882806691430170636) (lf 974899) (lf 974899))) (node (node (lf 828746454143238280) (lf 112155286831115) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505339063) (lf 1008905281033994292) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769369) (lf 1103490771094913056) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 7305766425083811184672) (lf 2483134469)) (node (lf 11208532131) (lf 8043591147639215128600) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 134705073340504) (lf 15504007331) (lf 15504007331))) (node (node (lf 647215) (lf 3391845) (lf 999900283755282474) (lf 647215)) (node (lf 1400875) (lf 8855247897879028072492) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1026932873683042380) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 101164197281800) (lf 1941677) (lf 1941677))) (node (node (lf 12147957909) (lf 1026915279751708683) (lf 8191291221909447508030) (lf 12147957909)) (node (lf 11216124826914795126800) (lf 7822239241346715402292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 1103472078054785036) (lf 16174948497) (lf 16174948497)) (node (lf 2040053) (lf 828744804740546580) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 9060728896) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 8412553067204515938358) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253867210) (lf 134701180977188) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3342661) (lf 6494019616045590200356) (lf 73735)) (node (lf 12148056227) (lf 8264979098121896673304) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 1026932871938015296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099008066820014244) (lf 5903633718300100444168) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288473613) (lf 3375473) (lf 891813893100847152) (lf 3288473613)) (node (lf 26941055131685) (lf 8486340038001930223660) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 9150621005030519259220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143398363182) (lf 828743704692031500) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10671562903) (lf 1035926877187244043) (lf 1071971067906162768) (lf 10671562903)) (node (lf 12148170915) (lf 9150422829054728552500) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1103478675661520916) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 936849887495585812) (lf 2023607) (lf 2023607))) (node (node (lf 120957017686156) (lf 116556688949259) (lf 120957017686156) (lf 120957017686156)) (node (lf 102816351084699) (lf 8265060179407863906358) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 134702523826218) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7231862351899992031258) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122437) (lf 3211601) (lf 855774095059959844) (lf 1122437)) (node (lf 1368103) (lf 8855355973274968883224) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 1117012562409111616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 6272613635771236352008) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 3219847) (lf 96764003287088) (lf 14027071633)) (node (lf 1062946280693907620) (lf 8486421102795223040044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448519) (lf 9150666047623862812768) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792661942320) (lf 7010483400919983849484) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48930482233353) (lf 1035927978913873974) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296319124) (lf 8043735278220454035508) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967005383) (lf 1103489670912180246) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 6051252714582900473878) (lf 1941725) (lf 1941725))) (node (node (lf 10671579287) (lf 123154363039840) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 8855473083357955145782) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 134703329247300) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 909811793030365210) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 6272631663363885400096) (lf 286725)) (node (lf 14966841503) (lf 125353386295396) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672799) (lf 1116992771602710582) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457315920) (lf 134705074077790) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 106507) (lf 3375445) (lf 999889283538681892) (lf 106507)) (node (lf 10847144912192639614982) (lf 8486457120597125791768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1892551) (lf 1117015860944044096) (lf 1892551) (lf 1892551)) (node (lf 1071983720075411622) (lf 720650713075810312) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 3441023) (lf 936853188446388286) (lf 1812111379)) (node (lf 3288719403) (lf 8412670155297269645356) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 9150666049822886068324) (lf 16040714443) (lf 16040714443)) (node (lf 132507191877809) (lf 6494019602851450667020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84122774184073) (lf 102263641604154) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 9150539922645040398388) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 1103512760656707606) (lf 16577716375) (lf 16577716375)) (node (lf 1720444884563509310) (lf 720658409657204758) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597575) (lf 3309873) (lf 828759099197227040) (lf 1597575)) (node (lf 10805780625) (lf 8264916047727113371672) (lf 10805780625) (lf 10805780625)) (node (lf 1597507) (lf 918836587021303866) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 134703462678598) (lf 1859683) (lf 1859683))) (node (node (lf 13758734477) (lf 3211615) (lf 855775194571587622) (lf 13758734477)) (node (lf 12416508041) (lf 9150666008041444212760) (lf 12416508041) (lf 12416508041)) (node (lf 12175202411205714526218) (lf 954875279644983372) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 7453250292487068925960) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801155093) (lf 1116976279532273688) (lf 999910180299456586) (lf 46732801155093)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 134702523547656) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 1071957875780075532) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 119852807749643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841239) (lf 8855473082258443518004) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 134700912672800) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7453250300183650320406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3277119) (lf 855771897110446112) (lf 9463472261)) (node (lf 12013854883) (lf 9150395792063801491480) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9150611983537613340730) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339076) (lf 5460866824533992112136) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695889) (lf 3408231) (lf 855777393594843178) (lf 1695889)) (node (lf 10994520702000933650442) (lf 7527091331768779194412) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920104516) (lf 8486484175180238897236) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676909) (lf 891787498916200456) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 819754091852234763) (lf 1071961172301643838) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 8855256909476329340980) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 1103486371706159116) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 720657310145576980) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 1035940073541779532) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 918834384642506806) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 134702523793446) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 891795196571336726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3293511) (lf 765702102512386084) (lf 1237127)) (node (lf 12148121765) (lf 918817891968090136) (lf 12148121765) (lf 12148121765)) (node (lf 14295801989) (lf 981901273039798336) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3359091) (lf 7231979457584931782704) (lf 3288604689)) (node (lf 3288703013) (lf 954857684640202796) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 8855464095949909688410) (lf 5436465227) (lf 5436465227)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 6715326495144419672198) (lf 98964502642699) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550824099) (lf 1008905279020466228) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522516036) (lf 1103496267847827476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307046488) (lf 855765300040679444) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375612447) (lf 1080983766396960858) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 8486457137089800208438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424664121374) (lf 134702523875376) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375385) (lf 765696604954247194) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 7231862355198526914592) (lf 286731)) (node (lf 53330676293663) (lf 1117019160485757030) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309471) (lf 1008908577555349562) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025212113) (lf 1103490773108179006) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155085) (lf 3539285) (lf 765703202024013862) (lf 1155085)) (node (lf 12282290339) (lf 8412724187497681911832) (lf 12282290339) (lf 12282290339)) (node (lf 13356277897) (lf 1117018059967332416) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243941) (lf 828752500516749320) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013707411) (lf 83571943604235) (lf 1071961177267748926) (lf 12013707411)) (node (lf 3154468903) (lf 954857687458938924) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 1080990362862747750) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837104) (lf 765688908372852748) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715094462601) (lf 981886979388424203) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503578646) (lf 8855419039062914973748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104726) (lf 134700510019610) (lf 135254830104726) (lf 135254830104726)) (node (lf 141303889133792) (lf 828752501456273430) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 873787397950718084) (lf 3424565) (lf 7674638256163890004000) (lf 873787397950718084)) (node (lf 1008894837821472912) (lf 9150359763266782461976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033746499) (lf 8486457139288823463994) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 134703731114058) (lf 6913024035) (lf 6913024035))) (node (node (lf 385041) (lf 3342687) (lf 7231916403891613597738) (lf 385041)) (node (lf 12416589961) (lf 810742495222071340) (lf 12416589961) (lf 12416589961)) (node (lf 13758980291) (lf 8486511192379956658252) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 7010555456314998652936) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 83418980840614172431630340) (lf 837764092583575563) (lf 130854232637528) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 1035922480751755308) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1103492968507588616) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 909804096448970764) (lf 2023651) (lf 2023651))) (node (node (lf 12550660251) (lf 125351036977163) (lf 12550660251) (lf 12550660251)) (node (lf 135802505322647) (lf 1080962875072053300) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 1103478676735262756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211529) (lf 7231916392896497319958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 891800694129475616) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7822239225953552613400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 1035930177333149754) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1603338648727093284) (lf 828739306377019400) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433759) (lf 3309929) (lf 936842186887659562) (lf 1433759)) (node (lf 11611234467) (lf 9150404810258172526636) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 9150593983432754987092) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 5534689831825006821388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84022336846697872777953286) (lf 954862086109429812) (lf 936857580050448454) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 7527109350565335220276) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 134699570364428) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 1026937269984591883) (lf 14832378005) (lf 14832378005)) (node (lf 1116994424628740248) (lf 1026920777310011446) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101305037) (lf 1103492970520854566) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 82470352125974) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 7674638258362913259556) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 1026904284635594776) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 1080980466318344256) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798918) (lf 675614716802023432) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3408249) (lf 7674728336952530599984) (lf 10805715085)) (node (lf 97318390292645) (lf 1035922479140831276) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8486529217773582450784) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346069) (lf 100059853537291) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557072917) (lf 1116991671687970868) (lf 3557072917) (lf 3557072917)) (node (lf 117112149942421) (lf 1103512760522489876) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437688) (lf 936830092259754004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 4228112407) (lf 1026943867054456843) (lf 4228112407) (lf 4228112407)) (node (lf 532533) (lf 8486511180285328752694) (lf 532533) (lf 532533)) (node (lf 123710025195727) (lf 1103492971191943216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 792718202718519322) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 7010510433512864399392) (lf 548899)) (node (lf 53330676293649) (lf 1117024657037197319) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015844126878) (lf 1116994970222854202) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890896033) (lf 134702925938750) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9887797121270329483274) (lf 3293529) (lf 882806693175001126) (lf 9887797121270329483274)) (node (lf 15503646887) (lf 1008889887871205400) (lf 15503646887) (lf 15503646887)) (node (lf 114362498449544) (lf 126452293746752) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621357445551800420) (lf 7674584199774221926408) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161207443) (lf 837753102634795032) (lf 107764488405060) (lf 14161207443)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395921) (lf 1103463281693196296) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011597390000) (lf 792710506137124876) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 101715631349897) (lf 1116994971229945914) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 8486511179185817124916) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769429) (lf 134702523744288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7674584207470803320854) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 101165807894560) (lf 2483101701)) (node (lf 2886000675) (lf 810731500105793560) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1103503968455868496) (lf 15369789603) (lf 15369789603))) (node (node (lf 647179) (lf 3490145) (lf 891813892698193962) (lf 647179)) (node (lf 101166211170440) (lf 8264952087519248678956) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698537163) (lf 8486529206778466173004) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 792708308187611144) (lf 1974509) (lf 1974509))) (node (node (lf 14295408787) (lf 954857684640038923) (lf 891817185730150462) (lf 14295408787)) (node (lf 62125695672337) (lf 6863008549512073887796) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 134699302060040) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 1071933684510818316) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 131948912050187) (lf 14698373275) (lf 14698373275)) (node (lf 9076626847213796245654) (lf 7822257256844736544822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1103490771363348516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 792716004769005590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1071944679627096096) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 837753097870065688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14295802051) (lf 954875276826345536) (lf 14295802051) (lf 14295802051)) (node (lf 1099008066820260004) (lf 7010429355525432049672) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1187857) (lf 3285391) (lf 1071950177185234986) (lf 1187857)) (node (lf 12550758563) (lf 7822257251347178405932) (lf 12550758563) (lf 12550758563)) (node (lf 130305886871693) (lf 9150611997831264501844) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10256632915856606773254) (lf 1026919680147488820) (lf 111057654448202) (lf 10256632915856606773254)) (node (lf 3959873587) (lf 8412553066105004310580) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 1103472078591655956) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 7010528441314304147476) (lf 16712130743) (lf 16712130743))) (node (node (lf 120957017735316) (lf 1117009263874179079) (lf 120957017735316) (lf 120957017735316)) (node (lf 105015911276715) (lf 100064014368822) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 134701315325990) (lf 1810637) (lf 1810637)) (node (lf 3277077) (lf 6493974574551758274586) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188963496839159814) (lf 3440973) (lf 7231979450987862016036) (lf 1188963496839159814)) (node (lf 125905692565637) (lf 83571339952152) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1026940568519524416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 6493947543058389352456) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 3506553) (lf 909823887658270768) (lf 11879456905)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8855473106447699329120) (lf 7449731143) (lf 7449731143)) (node (lf 62129454063665) (lf 675616915825278988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619751945) (lf 954863182198259723) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 8855355988668131672116) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 1103478675795738646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105565) (lf 6272586621870053474326) (lf 2105565) (lf 2105565))) (node (node (lf 10805829783) (lf 1080987063388209163) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8855464076158700388406) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 134701986414640) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 7674701303260138422298) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 7231889376796291186720) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 6641602569237720039448) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362592289) (lf 8265060181606887161914) (lf 4362592289) (lf 4362592289)) (node (lf 1153045214564941984) (lf 134703328591940) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112711552868493) (lf 3440987) (lf 101166210547750) (lf 112711552868493)) (node (lf 12416508069) (lf 1026904286380720152) (lf 12416508069) (lf 12416508069)) (node (lf 13960249480) (lf 8043735291414593568844) (lf 13960249480) (lf 13960249480)) (node (lf 16040960171) (lf 6494019600652427411464) (lf 16040960171) (lf 16040960171))) (node (node (lf 1220629) (lf 1026904286984699928) (lf 108864000032838) (lf 1220629)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540220432) (lf 1103472077786349576) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 828750302635278472) (lf 116553870213127) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107859607) (lf 8486529193584326639668) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248956297300) (lf 1103492970118201376) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3318163) (lf 747680007421476886) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 7453340377673756033056) (lf 4630618117)) (node (lf 11476967587) (lf 8264952076524132401176) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 9150593969139103825978) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 16442523736) (lf 1859779) (lf 1859779))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 101166479114282) (lf 81605370723245044590002182)) (node (lf 32438613270563) (lf 9150395803058917769260) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388921925) (lf 8855473095452583051340) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177957) (lf 999900281473581064) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295441557) (lf 1035922479140667403) (lf 936853183077679166) (lf 14295441557)) (node (lf 11216124835161333678096) (lf 8043600170231632674868) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353681) (lf 1103473177566429196) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007269) (lf 7010438369321756573716) (lf 2007269) (lf 2007269))) (node (node (lf 981886983952621714) (lf 8456241163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107974297) (lf 8486340043499488362550) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920078253867162) (lf 1103503965503078436) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 101165136936982) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3162439) (lf 7010528450110397169700) (lf 188423)) (node (lf 15369281699) (lf 8412553050711841521688) (lf 15369281699) (lf 15369281699)) (node (lf 14295867589) (lf 1035940071326974016) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 6051207670890045292552) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3408241) (lf 101166881636400) (lf 5435957261)) (node (lf 3288703019) (lf 8855274919476792344620) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898132620) (lf 1035944470984310868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541343790) (lf 7010429357724455305228) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 12282175639) (lf 1080962875676033076) (lf 130849266532440) (lf 12282175639)) (node (lf 12148170899) (lf 837768495193604148) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 134702523645972) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 101165002588180) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1008926169741606923) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 8412634131997808754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701903) (lf 1103486373719425066) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 7453223280784909303834) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10268844169) (lf 3244369) (lf 7453367401470543560740) (lf 10268844169)) (node (lf 56628540137507) (lf 9150503878454858579992) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893165251) (lf 119855223881792) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 828750301493461000) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3416479) (lf 1071953475720118320) (lf 14027202705)) (node (lf 1062946280693907596) (lf 8855355984270085161004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989007) (lf 1117015861346893920) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792259289136) (lf 720652912099065868) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10330573011789929414664) (lf 1080963973643681803) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098977826827436180) (lf 8265096207105371308084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967005335) (lf 1103496267982045206) (lf 14967005335) (lf 14967005335)) (node (lf 140753864851676) (lf 6272613643467817746454) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12819095707) (lf 1035953267681312868) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 9150620988537844842550) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690018385) (lf 134703463465030) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244321) (lf 936833391868379162) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p42205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc0ee52dd8692035296dc08b248d4b6615183b4a5af217c3d652d58cde23a446352d3a4d2087a968c42f09514b3e003806ea45348a405f52cd861e47da965c17d04354b2607f92c4a58f2184436c8fd10d94b1618d80d4a587022418a87c580ba02fc3e288fb0f5a01cc00391f8a4570d3406a45eb8f0217aa431c0bf245605423e4c0bf0f8a1f2447d88eb0f5a218c038800908e94a5e05f87c50f9223ec47587ad10c64a5c23a52c180d20c7406a524b80ee492c10f52bd83d6022495e52bf870e481a95ec10925770e1c92352b9883a0cfa95bc53301a94ad61c1841aa567029c27152b180660252957c0e309de1e62956c4e700ba48d2955c4eb255302fc3e288fb10f6147a953c53701a94a9602e800900e11f3e3e780bea533017494c52a38f02102a950c05d02e2054294fc60323114a763d8887e8f3301743cc5279a4f202fa935c17124d54a6e3e280bea53302fc3e288fb0f5a01ca8fcd1f905094a5e004807291d323fc4748724a517017494552958f62208a949d1ef00ed4a46070928f80ba01da946c52f0c494a2e01b806ea51305c40708309240d4a1e02e803900e14a16210833ea507180c290520780ba48cc45688130506004c0039206a46701743da87e3246548a69148288908f235c423520d817e483410f52818fbe1fca908c019017e48443ca527f915a207242cc8eb10b149f611f82fea4f7042c92952798f9e11ec434c84b10d1343668680be8f8f1f1c05f521387a602fc90981a4a31302fc29091890f8949de190870ca4eb492c10c527380ba0364048807124e31ec43de526f8212053a160c3d3058149b604582c0907f23fc41f526b80ba03840f18219029e49a63ef87fea4cf221442587c28f83207445687c08f3b22b43ce51e98a8a166c8f45265a3761822931c7470ec546c6482889d91fe2272478c8f311e11f363e680be911323fc4444817902e46c419c526183fe105a92fc1ff08354976348917ca4b713640544901920624048f047d38fa623f43d752598a02035292bc50d0bf549561cd841aa4a7019c101839b02cd494605f92111031493e47d8816a49b23ac407524b8ffe1ec647587b0a49305c410c524780be02fc9158156a48b2064917833c8f7723f43dd51f1a3e20cf2921d16b117547f6324872523fa22ea91bc08b00c208dc91b82c3101a490647e8818a45348a4407523f80c248da686c7c511f61ee2405c05301511e86023804903b51e7e66d8aa10b3634323c9c869017e1e843e744779016204c3c9879f0f5a219c23b523d8f9202fa3ccc0bf0f8a1f243c987990f5a218c23bc47700e548ee4758862a473204c4568866a46f08dc1425235885e11f2919c06f000a053a918c09106721eec917c8fd104148b627d80d4a44f489c05f47df91d61f7a915c7df245323ac3e452278f9646a40a748278f3e209a23bc00908ed489647d87daa447017c01b80e102e2488603791ef817e47bc3d647f591ae1fd290fc325082d480e901880aa43b07a40a7521b86520eda90cc8fb10151fc647e87f0a42f030c062841690bf23ec42f5215817e484e3f8921191fa1f1a907c7fb043548368f787faa41707e420b52098216059a3f0c7e111ae2042903c14f00de48163ed920391f61eb2900c7fd23ff23f43e951fd9206239a8fdc79f102547e640980bf0f3e1f328fbc237050547d608981bea3e70ce48f8c0bf103e47be47d87c4a3db030c062841a91c7242437d87a58f4a238a8b8c7470f0a45b43b044158e8e45c2209c415019e104a41ec74108be174c2b947a98f5220f28f5c24704921cea8f4c5690f4f22343b287a711ed479e8ea87ab8f5624028f2c15f076d478e04e84e2a3c31d1c3c3482d91fe20b28efc74323bd1eae3d588ed0ec9477e1ac837ca3bb2b6c1f48aec8ed71cf43c4876aa3b71d1c3b251d9a34200ba8ebc88b0ad147563a78786906f240c41b43cb8e7a0d6c1e5837ca3a7181c8e8c88911fe22ca8e7c7410a96175409f8574a39b021424e488b91e6222a8e5c11b02321cea3f5c7a70fd5226e481889aa393226c48188eca38f1cf43b547a38f4620ec1c7482f91e620ba8e2c32505b1470e35d85c9096213728e0c7830df246fe480890311b946f630391bb91e223cc45a51b98e7e19543be8572a36f1d3c1fe838ca31716142be811c997713a437b918a8b2710ec2c94cb9997232ec3478695198132ee6618691197d32e665d8cb90d2632da3b8c78b0ee146d619e91b3901646c647d881ea35f030c06385faa35b0024002800109d211d40a891ab90ca46a646b87e0a34f0d6c1bd51a583f617ea8d1c0cd005d468612082430e75467e3aa876aa33b1c3438b83212337143406a51998b9e137a8cbc72f0e6a163a8c5c009000211d48c5851ea32b1d4c3b7460b8bba182a452c8fb1149464e2e784e2a3231cf43b8518f81f60d428c6c51d2317217c8c4c8fb10f5461e19086ec8b27140c25d458d8b261cc42c651858c32185c3bf460f8c22183c3bf5183886a133c13cc4fb097509962aa85570e721cac1bd827904ca00ba8c0c5d70efd45fe12282d8a2fb1d8c324917b91de22f647f88bca2f3173c3bf51778cfe45828bac1110236075a8b9c52b0a7603528b8c76322df1e148b6c8ed22d7240c48051698e961d928b3cc6f07e22c2a8b2c54f0aa200ba8b1c3350dfd458612283230535) (q (ReplayFast.packedGroup 6 0x4eee9018282a7730d641bd53b789d622e29dac067040603529d9c613045d4ec601984c5275f01c49d6d27101254eae3db93a9910a14829d3c20502cd4e9635d86b2a74718cc32a52ff80ce4bfa172c2e501211c2638587090efd4e8606c803300e14e7e189923ca73b081c208539b87a60c443f7924f2736004c163539b87a607ac0d25399870610629cbc41708320d841f25395863e081c9775393840e466a9c8c54b10794e3e302851ca71b10a423a538b8dca03529c4c6dd10962052988c20300ce4c429c3c7bb0ff94e16142801708f94e0e2869342a7030c2433286f30db9466e196919aa6ff18cc359537d812204ac3ea87bca6f718e434451598d6e1aca8aad15909f245529bcc7ef034d4dde2628092a6eb1eb4039537382560fcc04853718c0a086a9b7c151235200629b6c0c5018610629b5c2fb0efd4da6302928f26cf1ecc400821aa4d3180410d926902a146d618486650de646d4142520f81d2483a9b2c64504b14d8e014827aa6c304d412e802ea6bf1594096520f8c0a22e4907535d840e4c029adc4bd0a3d4d660a89281034d4d5e35986330c8209ea9aac2e1006602429a9c2372432493c14182c707064c9a9a8c5a7034d4d3e1e881a4a69b468413d534b80e6480c9665349806e01ca98ac0e326294d1e8fd87b5251d4d163a1873d079d4d0e19686eca68310a423e533f89b602a299ec2032677042c0b353398c5245f299bc5390e2d4cd619692e8a66700ec04853318d7a0bf2997c5310e2d4916183924505854cb635d877ea65700a408a837d04f54ca6912921ca64f0f4420853258f6201c2991c1e1264300d4037531f8f5a4a3a92dc0f324b5205e04582dd046a205a98ed20500e14c6e21c84370e754c660f688b8a62f01c4902921ca62b1bd4276851ea6030cb420c52f38c2a1dfa975c0e3060e00dc16e823505864a0c40d52e38f124642968c3e5082548c606e803d05d248c295ec09125061ef2958c17124394abe1f5812aa54347ec3da8072a53705a494743b98eba0eca1d8c3b10e660ee2944c289250b48e423e52838f6201ca03bc05d00ed492e02e924a902f0c1c40b5231810e48c2939c08725d547e603091f8a46f03ac9715235811a4aba23bc06308ed488e0f19222903b0c4440e440b80c2102a160c08b0581467e072851c997713ac941490386164a1247fc08d25a117ae27c85ea91fb0c5495e48fb89e248d2479c08724e523ae0758cba91cf01ac97948e583c64a8246dc1e32511236604392b091af0c3c91b407380ba01ca03ac05d00e901c602e8070834b02240d2428380c20a0a04ac08701290b0e04582c2834f02240d341ab811206aa23cc06308f102460438090894f0234253447580c611d223ec06308f911ee031847a850f0184143428b80c20a2a144c0610511055e02f815682a3017c0a8415380be054a0aac05f02a9053e02f814e894b02342524093810e024a04bc087012d234e28a84c6858f022c16344a9811a12a2162c08b058906a604481a891a31cf48cf48cf831a4c02464c8f3119120ee479883a917f23cc45f487591fe21d23cbc8eb0f2d233647588cc912723ac449480791d6201a3eac8eb0fa922e647d929a8f2323ec3c8486b91f6234a429c8fb10d521464298850906b214c41a47ed90a61fb245bc8b9116d228e45c88a2911b22e444648cb91ca232a43cc8e510f1230647288c08e4b240c39248c592062312425c84b11b522be42588d0915b212c457489990962262442c84b11092176425885c915722b446c4895915a233a404c8ad10111e6e46b879a90af235c455484391ae2252400c8d710011e5647e8794908323f442b480591fa2012392c8e70e490fd642083f48f37210c1fa40198f3600623cbc79700311e563ca80188f231e4400c406f81c20174037531387a607ac1888408a59b0184966521d8212017c90e52f983c24be23b8c73d0ee1465639e91948caf1cfc32b437f8e860dfa8bbc06922ed0a6e034829a8aeb1d042ba416780ce059a32ac73f0ca9197639f865c8cb31cfc32c465b8e7e196a2bdc7410af515de3a085768ae71d042b945798e8215e21bec74306f90e063a1838086f71d0c1bd476f8e7a1dba3b6c73d0ed949ee0c4927aa34f1d0c8d3516180d24582988c32d24b1205e40b82c2a61f019c0fb818d02cd01be93a806ea41307dc033818524114be604492f8a4971814925530d8c7e00ba985c4db23094bd603381f70316059a917c30b01ce108419c481d811607ac1e9881c903348bc40c52cf811207ac1e98109062a08dc40ec2c725ea2072937c1eb00c20e1c937407781c601da3edc1eb01c601741e9830b24de1f6c47d87ad00ba022c91988ad103a4b3c16351f78bf621262a985c2908b1af417f480f915a2122205c31503d60f4c8fb840b101e23ac4224871909621c2984c4550a6213723f7c8fb0fdd204e04380dd05d200f4048479d80321e744095307805611c2982c20125dd4c0e3488bcea60301a40fb839f02cd4bfe0fb80d4a5fb00b423852fb890e1642928d251058d1f2e37b8520850b018414240bf8f9602fa97cc10703494bde2608cb8a5eb22b43fb81a4a45301841c39228a5e703fc978c4fd01a94bbe07f92ed89fe0352975cd0d01294ba628580d4a5cf0d1c06a52e581ee03523ebc8d70fad4b8e37a851ea5c3108410c52df81fa) (ReplayFast.packedGroup 6 0xf6c8e254178eae0f043b642f985f2504607880a8a3cf100c8f3540f8bae029c0ee540d8d7a1dfa8fec50d230d28561f78b5e942318a43244a0d8ce2231445d4a018c5247f24f9c60913cb22dc48549d3827a0df24e4c26706f526ce1f78c12932717542ba495d8b9a15ca49fc5530b7d0f2ea0783ca8b63174449143cb879627cc2e885b11422248e3c5873d0efd0f2ea0689e50b62284450a8089011a50dc450887912460f2c500893f0f1228343198655088e118446989c8927f16c44688a10879750344f2808d01122854a1b88a110f2248ca1389d3010e0f2c2eb946f1391248e35b86bb141a50444e443cba82e509c4e9808d01122854a0689e5286e228443c85b114221cf4043808b0efe1e244d98a0d07de0fa41f8941112ba264c49f89c907960b4405389230b323c3aa0bd42713a650344f2811f28661664491813d282d509e0468089142a50344f29437114221e42ea942728f551f62b987350ca951ee04680870af6111c22f84cb139151e61928418a8ef15342b954758d6e1dfaa39c0f30a8151c60538302a8d71e243bf54658d7e1c5aa13c9b307de05144ae541f81e602a2a0cd1c70e5e195a2d8d4270b6250644e9943913ca2854044808d0ba617344e489f3286e22842a58879283d509e2d8941913a60234043857b0aea111c22f9427139251664508879099551262ee8608a873171c2a68574a85312c49ed5419a832165c2cd89f328b2248aa0cca15283223bc8ed541f811a021c2bb844709955066a1486b7113a50e44f9941f0f1a5062a1cc89d142a0224046943713ca5036a06893f13660fa41f7899328922572a14c89d142a02240469429283e27cc2e59438a853283444e88750b620234a3589f32852274ca138579088e234c22f89c8a8535194500869510ea16c450a87470b2e50443b0940d139223dc49f86bb116e51b42239428a8db222445e86470e3e159aa35d465140221d42d8808d010e51ac4e4946d13a651be22484caa8db2274a36546b913a16c4a3589d328db509c2ba546b913a0224046940113ca12c4046889d011250049ed89e4a8d315342bc54658b6226cc1f783f107d22574a32893ea8cf09d41bf5465932609d4a31c35b06fd50a60539428a8c31724053945f836e076aa2ec75d0b29516e3ae83b4a8b316c4114808503420f1ca0b545781f6186c0fd919ca8ab1e343bf5453810a0682a28c78d0a721892a27c35507fa0e3aa26c54b0ae9500e2ec91e092231d740af83b48b63505c2d889e5023e051409e89d31246166ca1945b18aa616c44f985c5142a1d1ca01899313660fbc4ae81b7028a04f40a085bf13a6248c2ec859b1221512e3a1877ea89306dca21c35b28830b441f2543b8c661ab22d8d43b13a6165c08f88b5023e16c4a1d89d30b2e5104a1989e5011a021c30385d9288623bc43a84c91392511e2e484b10b7951162e59430a8872854a1d89d30b2e476aa20d4330aa62792a1dc54b287550fe3ae815f0b1d50ee2d88a150e8e17540a2813f12ba248c2ce876511ee22dc1f58607132617642ee89e5286306dc2df51bb8c1a46ec3b245b1a862274c2d8859d239e248a8dcc465237116c6a1889d3010e16c44f2943b0bb2180c2e3854d0b7e071c0e08efea87750c44e98a150e8e1d9447b88b70c1204fca1d89228b6328543a38089011a1774a0485b0a87b17542b9543b842a26caa1cc9e5286f17742d85427811202342a1854d284d50c608f8597286650c44f25435810a127aa19c089011a50048ebc54523ae227aa18c11f0b2e28543a394310a1e22242b684472866470c4e4491192221d92a19c4470a2a11245068a010d7e4e8a488c11f142a1d1c48888ef11da22248b585690f0e150c1fb85c307c2043c1b384b9005d50c64778764916b22cc45a888911e215a438d8764a85f0854306542d828615e231ac6370c6a00baa15c50f0c0d50a60ee84e30416143c306522b868a48aaa13c5b313c95096115822301a9508e0a2837ea84304fc2ba541f811202342e285cd13ca50044e9541d85a21abaa0dc2d107bd50663bf8743282f25741f789b2a82b0b44a09c35b07bd504604680872815503e35e893f281b0fc44d9540b8a2a1322a04c89f280f23c43b2453f89fe14fc06a5405828a15d2a01c3e9136550062a285b2a4bf0c941ed925ea7ff0184433923b23f648f400782849ff3023427988b89f8703bc06a4f7b8b92170a7bccf7903d23f0a7bccf7b1ef207c47fc4f7b83de07ac0f98f7a9f8707b40f58fc2a7fb1eec4304f1581ca03640718f14a7f710bc9fcc47d27ef4b5c03953f583f603f497648fb80be23ec8d58156a7e70c2c2108408a7e300e49f7c0e300e54fb631c86aca7d717440ee53e9a5ae01c29f3c11325e94f962fb85530b794f8e36484e08c471bc433186dc8c3b188c3bb861ca70f02449c3821aa7c306240b353df8842079403753dd83de0e1c0a753db8aa617142f685bca7b306840b353d781be00fc2628094a6ff1ae49bf53d585ba08d492253d383ee08ba9e8c1f9045d4f3e3838350a61b190498653cd8baa1dfa40ec10910394f2e9e3880c887b10fc21e873aa79321a423a521381160c44909525181160c441e99250a78f490416353c5a4060a12937c38724de1f8414153c3870e041496687e1029d4f060028074a77f152c2b9533f85f24cfa9dec2332516))) (q (ReplayFast.packedGroup 6 0x37c2748429271a218491d884110fe11342cc851cabf7022403181ed0f264e32a9fc7490c5254fc3b155b38c521a44ad98762aabb19b4aae55f98bae0772afbc72b0e4e1652afac5450acd57b6af688f68f571eac3c155f38dc61a1aaf8c1e301ce218aaf7c38324bd57ae033806b0b1a033406495eaabdb22dc30655eba87217ea427c8b7109d57a60f88150abcf0ba411983092bce1ef4403924d29c60a0c1b58383079d579e1748090abcb50cc37a95e387e20cf2af0c1ef2b51577e2ae812cabbb172426f55db8eba0eeaaecc5d52899575e01d812cabab04b43ea87f2aba7130c04955d18cce0c2407393ff08fa004400b9564ab9f01ac03495cd8eb21a22ae5c38711b54d9e9b38070ab930ba404a55c784660a0aae2c6cd0cdd570e36683fd29b1570639c87330b2956fe07183091172218c3d6800500e156f611b91f8a47f0c3c91f55bb9202498aadcc805104156de361877eab6b05cc0f1821eaac30b841748e8a847706dcab04239847608e439255b38e4a23b2ad8c865247646a491e800d02a156be3188656ab5b1cd43978590ab571d0c8c055a9862a4afa345c7592b051a1e345872f0d0d569e008847cab4b1c2415c55a3a44a053aad0c7470f05567e25886aca5671b24959495f87de257aacec2332ac9566e9328766a9d307a4a7455998b8e1dfaabac3c52ae94fe600b800727f1565e25e8470ab2b1afc32a5593889e21043d755918c52191aac7c7ad10be11d29fed3fd01255636093856cab174a2c3d6828111715626035806509393b363aa95829d8f01ac0328ecd0cda3b1aac3d295067955feabf8fc6aafb0334064806b00ce55f42fd558580d2019c0328e9d1f3e05c480c558380d6019cac0c54b0b2155fe06680c900d6019c2fd87552afb154c2c8557b9d7a05cc733557985161f840ab557782e240e2abac0cb019201a403383b10eae0edc1b08416aae7172c0db81d6aae3253c1f789a0aadf0cbc15a556d8b961dfaab5c06900ce0d641db55698f662194952d2a508e9559e35486ab0d054fce0f293f2aacb0c248fc447788ee0a12ab1c7350e72093aab0c36107c1557e119955d862e0a12aadd43d028d556628e9283a50621fa437c85910dd555e37486390d05555626a9553886a12eaaa8c107034d52ae1e982e12aa206940028013295555463fb87f524fe1efc16080070121553e2d581aaa54707cc18c92a2a9570c1ca55554d83d204240ab554b80be07c43e655498aaa110c39d55478b72164a38ac30f05151c4638887750e295516352873aaa87186c7e39172aa8307649f5810d037d54fe47788bd0c8d54f63a48760aa77152ca9cc75d0e7554de3ab83c50ed91c863908370aa6b1d742c743bf877e477aa99c1f92945158e38f85630c9954c625884e0aa5f18cc16586aeaa5b1d742c5552b8eee1dd425584de82730d7c09c837eaa5317742d655278d92029c17f552588b211a40175307803a4c1a470c8bf11c1548e1338380aa43119424d53c5a78a01ca85fd0bf1e4a0b84871551f810a067aa8ed16b0f09546e4468566aa331afc3bf55178bae137aa8ac6cb0f09544e47c8764916b22d430452fb8eb24beaa88c5cd2899543e37088ab0f9954362018414aa170b8c16e8f129e033c041709068aa1315142b44f53aa1205d41c38f52aa13395c0ba8f62aa0f1b0c17f550580664fee27793fa8f530e3c3d487628f471e8c4835503871e1ea63d488f8aa03223447b9168a9ff17742d754fd806601c493888d8a9f748140a754f98ee653de125824d0e7553d644e88b30c1153ce277842f258f11f496384a8a9e303fc2a054ef80c208cc3c854ed89e653ae217866d08f953a60848862a9cf023427888b8a9cb0c540f9923ca9c708cc12b54e181c6039483754df82ea0552a6ec5ff0bd1536e07882f1015153663a68784a9af03eca4754d581f6534e0fd80d4a9a30c6c17794cf847e0b627b0cf2500763d82591cc8b07e22c8aa66cb2f07e2325a594cb2907e23242a65cc9507e22cb2a64cc9907e22cc2480c90111d9531e2a285aea98b1a54327917b0ec552f659a83f119392c5e58b8c7ca9772c341f88c70a90f52ec1e794bd03f208bc20994c70c261064065832507ca07040d9837f290e09b412e94c50939531e0fc8413298e034c20c54c79f8e07e4a5183e5038206cc1bf930f04da09742c694c5890200ba7e3c0671f8d50c62a99430a80b17442a59404a987130425f8ee0962f0fc458b54c18df652fe3d288f4a97b0d6c20954bb83f23f22a5cd3e908e952de77481751d9d521e156837f290d52d635a86bb09753f26a42822e9f8f01ac2c64f9d81fa03bc773471d9f8e3f243328f9c872713a49fb847a87170e2c38e8392a9670b7493654b18066130404954af8cda11eaa55c2e1295552b602a8146a95702443e0926ca95319fc14d54a783d204240d254a5a53a147a9afc04326bd528e19280d4a9431aec357549f8f6601c2a4ec0352937039403854998aca16823e9c5650fa601c2a4bc3d90825525608281091da11f4e3e9812c89b7136c05486c30a81524e9d58070a9231e543d7548f83f20352a46c03500e1218e02f8862a91707a40d2928102a1522602c802ea90f0f3ca42c75529071e2c8e354818c761d6c39d4819860e0ce440c926ca8ff0c1c11a82dd058551ee27b866308f950ce37a833ea84f) (q (ReplayFast.packedGroup 6 0x44f43029044aee718042ff9040a283410c89d860322815dc61b38369005d5dbe0eb81db01de08babb6c12d2402086abb5c54b28795d762ea975caed31d6c14b86310d095d9ea609262aecb1b3434986f8aec70fcc1f78aeaaec3068c2d9575f84b60c02baec13f0af55d6e1f78c82aeb30fbc6455757854a1a1a235c5d3014611ac27156f78baa5bdabaac3f315dd5d4e1b0953aaea31cdc1ef5265a4ca1d92ba7c63704be195aba6c7590e755d2e2e3854d00b201542bc56a3ad464782ba4c41907bd546e1f88ab29187546c46157478882162a8f1c5d723c55d160e58300ae870fbc57257419156219ab9fcb6b07e22aeab9cc3ef2e715c9e3c6973e957f5c9c55f573f8ba2186a55bcab716cd5cf61f78c94ae771124a36573987e62bcab9bc3f315d12ade1f88ab6ae6b2d9455ac3f115692b06560973387de0fcc57a4ac195820fc45b8573187de3202b97c3ef19115cb63aa873aae571c9c3948682ae53143c3658710ae4f0fc45b75725912a219a2b6c56d11855c8e1f88b60ae432314476571f84aa4976314874924b95c761aa87510e495c6e1a78716a4ef49dc38b57198b761ceab8bc3f315d92ae61f88ab8aa6f1e24a9b52e7869e4b9ab8ac759090e162ab80c7492e015c4e36596c0ac9f172cb275711853a1c42b87c5390e195c361f7970b87e62b9ab84c34b05f95c1e14b8688adf30d2cb7c456d911a15b2b82c4fb0a0e1c4ab81d5250ca9158e2b18566ae031a443b156ff86961c5ab7ec7590d055bee24a804d09395be613582fcace310d4b384f398e8e1d3c5f84f3383ea07e41f14f199e663c6437b8f38ac7758ec2c656f7a2ca15cc2ba8435026e00bab7ac0d1083147268e485b2ade70c94930568987d65a22b78c02b0042051ab77c3e916a55bb61f48b58add72d54b74c3e916cd5a0eb41968587d65a12b73c3ef07d6303ab72c3ef2dc70fac60656e187d22d92b6fc3ef18dd5b761f78c76adb70fbc63d56d983460762b6bc3ef19215b561f78c8eada70fbc64c56d186aa0dc2b67c555005d5b361f78c6aad97049c8f456c987de31cab63c3ef18e131fe1f78c7ead8b0fbc63e56c386960c0ab60c74f07fa1e12b5fc22101a95af607e81d8ad77228c4858782ad7315acb5bc88d1185110e22184350ca950263a3859728125a62b5ac6932d675a84b3cd679120d5ac62ab802ead5f057c2c6553d8d2654f28b8c6cd0d2645c2b56c7230ad15aae0a4858cad531a5437d56a791de1d8ab52c8ef0ecd5a8e1fb81a307c1475e8eb9698ad431d343668782ad3f1d542c5569d881e0ed2b4dc7530d055a662a29528ad2f00bc1b496958aae1ceab49c5dd23c15a46a3688eead1f1774add568d81d64aa2a35c73d28d518863c68620ad171e9c2b6568987de305ab43c5970ad95a161f78c0aad072d44b40c3e916c559fe067822eacfb2dc41f48b5e920324043b2567b80b2138a236c46d04ee196ab3cc8f124c559de3a3917d86de45f2b3ac6cd29b159ce0fa80d4ace309ac32d566f84d61972b36c26b0cad59ae4778760acd302140cc5667acce17fc3028da4accf368c3018e3caccb165c2cc8a46aab30394aac55418ba25502a55c30b2955479e3a791e6a70f036c9c353d9840a4f629b0c26d26c149a60f39268a42707ac909536981ca4da2928c1eb24a1492e072924aa657042c99555fb81ca5872506c68f1419571627a95faaa7f1a44a9f55698e9a5712a85c0e52ad13c06a858f00a86703aca1954e580c25392965c0e12595537627594dc872703941c948fb83e223ea311c4f70c454f0e0f793c2a4df0c54937523789da48dab00c6bd2c01598e07d93d2abaf041caeb55c9807a5722aa7c1ed2a9d54c62e49530aa771d04a9d566183e2055a26dc0f309b5538e01b94e2a95f13dca57537781be4ddaa6bc31f29ad522e084948aa66f1e3499b532f8d824cba9d8c0df27614c8e0bb932285830c441604cbb81d232ea481c0e71205597e27984a8acbb13bc47f45eb83e617aab28c5cb2ca15836100960cabd75444af552b38bae4acaa97c6bd2a5d596e3478a10a9530caca54565987fa4752a18c5cb28614cfe079933e91b3036446c543b8d7250ea1dfc13d077d45fe191917eacaf014413d56558cda11dab29c71f0b6559460db85c0ac9f06dcb26c5bf0e720f92b25c50d2c930c9c06a56438a2a181a9fcd64327f1591e1f7964587d62622b21c6bd2c830fbc1f9893090ef21dc45f888b0ada159c1b78562ac7f0d841d9563d879a4642b1dd52d24114fe635e892d07e2252a3e4c7c900060044a5c4287a7f20a1ab1cc7370d1158de31986b90cad52d6a5a86aeac6b05c4ad4563381c611dab18c739076d58be0bb803527bd58b61ad83e0ac5710a423c562985ba48ba23bd3f908ed589e2869625840e17ea38ac2370e29588e1f583e9146d588634a8693188529f654d8a7d08922a22b0fc75d0b0a0eda479c03311e5466e03280ed233558763028520ac371f840aa561984660c5414156178a9a16fab0ac63d005d584e1f2841aac23046c2dd81bea4ab07fc1ed832524a9583e0228645089d583628285b90bf5582e0899252ac131aec31f84af0d59581e01084352a920d64aad53e182160e5c9f0560584061062b01c23d0535580616882fc941b18a450886cd141906ae94081aaabff0c2c07591898dee4622afec4c5007e) (ReplayFast.packedGroup 6 0x172cc1b58d9851e093ac6bc7f10f5d635633e873a94970fec52558d3840e105ac1bd8370b864f9410080d4b1a305740cf46378c6e098c32b58cf818a59fac66c1f5037d632e0ee81d9021a52b2c64c057028d631e1b281beb11b623464e58c583f20752c61c5292a55630601781b3227962fe2aa8444b17b056408e586186c26182c5dc1bf019200babd8c75d2f6162e60fc94789117222cb4c58b786b25202c5ac6e7313a1c4ac59c6e70d5d2ab61f48aacb16317b449f58af8dc61abab4ac7592d2962b635f8656a29304ec02d5135a29244d2c55d0bb21be0b8479158a98bf65834c53c20707c141c60d9813503b53c0e78190b31e2e0b8c8384f039e060b741748f0e9e073c0c1709066b14b0ff41fd8ac2b14761c4a9c58a1827a08ba8a4d1490f02452ac4fc3f9169560be0da982eaa73154ca9c589d86360c84357589b86360b62c4cc0590ca9625e1f48ae2a6ef00fc9bb589586b60df27a3c1fd0226059a7a0c435005d39be1f983eb15b139667378f471cb205c47a0589382a2003445c4f87820a0542737ce871cde05dc7c34e8782d605b47435891888212eac29c78723aa614ac47c165076d623662a83f9180d622e31986bf28761acc11f9876b1130d64a9c5887979617745e65885836216faa81c7472a06476ac26d84d1ec5620e1f683f1183161b63ad98710e756126c24986cb1030c7434250b5886661ca839d0b520e60b7486c587f8d7e61dca1d587d8a9a60dac3dd0df20ea0b7485d58798eba5a52c3bc6b30dce0b62c3ac135005d61ce1ae835f005d61c61b19870a4b7014c92d587186ca00ba8b7c74722dd1eae3a387aaab7f0184adf583db07a5dbac37c17d26d161b660b840317a961ae0da85c2b0d330641f58b70b0cf04e41bf835d005d61963ae855706ca1ceac31c5d522ca00bc09b8574a8ab1744a2a55dbac4e17ec10295da8413088410458618eba4792a8bc0a72a2d617e0af83b0b0bb04f41c0585baa5a61663ae87390765615e2cb8bb6b0ab08a430e58538e9a2ffac26d84d1f81614688490df084240dac27c3f914c961360b68ec28f93018c3e4584b9816100c5e4584987fa0fec5e15847986a0fa4639584582ca5172c21cc7d0bba321ac20c83b120d043e08781110e7560fe06380d1045d5afe11396beb07b07ec0eb53e38bae4f8ac1dc77703ad60e676588f31e6960de2e585bcb06b18ccb36c6bd2cd960ce87483d31fd9494611b9250b063026c0ec5541a84a035404d9540b05f156c2df582d8bea05942ca57818ec6498cbc056719672100c5a6564d8c661af416886af2ce206dc2e5964d07c60cb41039396ace360b4b3851b187fa46c2c16c6bd05a2029c1358300acf359e4ad0582ba49e1feab38c2d10c661af435986af0a0e59c425d40278036009c032806b08e2126ac14c2292a3f057c1e1951eb04f0fc41f98b6cb04b12848cc58238d2a0ff420a582189021272c0fc591274e162a602c7470e963012c0ec6910d2a2e9ac0dc1b70b85606617488f2b02f088c0e09478b02b08a43125813aefa1d82c08c3ef15615f5618f8418aef35de4bea580fafe60deac06c5552a921112c05c4472a7d60261f78b88b00f17b4a185805966209545d658039e6e0ba484558018ea6520a29ac5350a4e0352bffc59d15095ff60a295d8aff702a40ec57938eb21cecb0ac63b2c2918f631e9792aff306dc1f057f78a8a5a8e47788ed113a45acb5185ae92031d1c48057f5836e5fd4a1856c5ad8a2e42bfac5f928f15fce12e826d005d5fc63ad82972fdf18ec2418688afdb0cb41948686afd7121c24a57918eba5e428d8c5dd29fe46c48ea4b07960e31aabf4cb2707e2323abf3d2670a395f96042849aafc703ac37a830d23e154761a7853d0e212376a8e88dcaec702fc42b85e4abf3028cafc4ab7aec62ada4f9c9f30f0d4d8e02a9362afc308542cc8608afbf09441bf57dd8eaa1daa592c3f116495f6e1e4876eafb30f343b7577987de5de2bead7d516d95f5e1f78c8cafab0fcc5784b0787e22c1abe9c35105695f4622f975caf9f007c0148146af9b12142c6571798ee0fc458852b78a4a4ada974c06b25d12ae6b8b83ef15715c5eb8b8b68af975f1cb9bd73716c95f260db9776af8f0fbcb9a57c5ae162d8abe1cae507e62d82be0c58f0b2214242fd57bf83ae0764bdec04f028d45be8b78764af770fc44d557b981fa08bcbdbc0d10a815ed61f88b2eaf6726e44a0c3f112815ec62aa873aaf5f0fc449d57ad87e22c22bd5c4a128015ea663c83f11625501e2ee87470b2e501c44f890729fe47840d183f72c595e9e8ff886096032c041f88c62af4b2c3c1f88c729117227c44595f4af47014c0ed57a1878a1dbabcfc29f0d115e76b2c8bd8a8f30f94a3c83e0af3711a432c57998bb250c2a9ed765297e54f2bcbc8f5119619c2bc6c7592f195e56243849caf270a44344579187864792b7ec4872df95e3e3ad978d890e1a223d3c74b0f4e57d28ded1bd0ec95e2e0eb81db01de02a2bc4c15f2bb553fe2a294feae7309c432e4abfae722afabc3cc7107de2e1aa8dd70d2a362d8abc2c74b0e922f9a668ccd10b3a2a32bc1c3550e960e32bc0c74917555dfebb883deaefb1d1c3a5874918015c8eb918ab0aef70fc45555779957a0fc45b65777aede0f84bbac1f903ad5dce2ea857aa27b5dc41f05045aee6)))) (q (q (ReplayFast.packedGroup 6 0x42de37193eca15b0c9cc755039a4862aa2108c04b030e042c24982a1055a08449d383b930b20ddcaad42118096061c24882ad05420aac2499991042140ce1848ff58cce4ffa7f9c667062a4a22108c10b00ce616c7a38167019e077c81c8ff3042240ec80e9015206640d43339909247248fa108cfeb32920844871911f222e428c7fa80e706125712108cff330b608447f190952132424484b80e706165712108c2112206438486c4ff3847e00bc2aa955b04ce58b416c421187c608427f5c7590c7a5fbc0174211842244743338ff3216e446c1e98601182e303c34985391829084618a84211fd6436c86e90ad0cce57141e9821114c1447664b8c1308062f4288acbd526062f42870c4f52ba140e6085816703be40e48509131223a4454333962b10ce47ec8708667247e42f4ae884f709de44cc3549126b323042cc2d92f4acab13dcb2a5593807210ac2619593331f0364039598d83ca03a43e7598b8ba615ea9bdd37b0dd94a1611b84f7250952fea5f86feaaf7087440088249d6b55ec0be81711f753a6674c817d02e23ed274cceb51cc927c674c817d13e13ad60b98eb49d333a640b98e5eb31304240a859878212069acc2c7ff330748ecbe45981a9ee0b62cbfc5050b72554acbec5052aa565ee0f1817100dd65e61f58256a52b4a5419c5977885e13bc23e5975904e240acb9c08b01123be2cb8c6512e85206611a82dd103165be76d8ed5102e3b62cb6cedf1d9e3b4476b92cf1db14b4e0f192d3029d65ae0b58edcb2d30c1c19f596790ba1f0abd0c7572f41659635e85b0b2c703d49e953718f1618928a0c0e926e141168229140b2c35dbc0fb81d6b2bf01240a3595d81ea08ba681ccef19a6165c681595b8cca557c40a88af0d2d4ffe9ff847d0022656600b91f8ae835d0436e595789f213b430355778d7255dacaac05f00c20e42ca9c77505f919ce34886729ef712c47bd46d38da6177c3c159518e924ce2ca7c0e32b0e01ca97ec05925fa09eaca6c4e70a3d652e2c58591040a035429e808309395d0e02c827a95635d0c55859498eaa1dbaca3c3c904de0dec39987370eda1dd432b594584de58da099d873005e04cc1be5943810a5e52ca0c539093d64fe1c6839103de0542c9ec5cb28d564ee28284bab2731ce4399858e960b2c14513859714452c365868b1f0b3228ba582c59d0b362c12c5bc743316d229e2f281a70fe2229ac9bc6f911c3238432359359876100c5f659338ba6138ac98c32f057164be31c8684b25b45942b95705ae0a1b94356592b91962422c94c4b90b79649e0f98405323964963499262b247155c2c85243acea490cb2d59218cfe126ac8fd1610565647607584eb23e5646e02c8f40a8e71344a3959199166241430386f10f0539e607180eb1cf1645e3368665223d58ce1849632b22b22f4444864f06de15aa3d1c74f0f464752c89d3f509fa162ac88c1f501fa48b200cc42b008a0062c87c0eb067a147c4428828b1af00d408380e1034e635c038590d897e583ac85c1f11f0d642627a938cb20f13a49c658ff81f2019410392ecaf9313bc2178474af77041c0f081a6a75f130c9d7424d85b2093435657af8c02079c96547d3806a1f4abaec4292c2f159422655778c661abaab5c5c72c2d27c60b88f989307427c1c3910892cb18e4a0e495baafe24ec4b289830b3a165c4ad89a11237473c48d495b927625944c1859d0b2e1d641f7895b129e244c4f8975c932f0fa44cb496592ca25b4abf899987de25824c3c4ed042e4aa24c1c96107de25b6abf89b892cb63f44b24969841606624b2c733019a032403580670eba25944b689bd0b1a24042fd84032fea261a4b2c75d01921d143b288ed22d61ccc066806b00ce25944cc89830b1a0fec2fd97f512d1266606680c900d6019cb2c83f913321634bfa85fa92cb24044b24fbd9f7a55dc75f496587de2592932c5cb2f9127f625086ac93f354fc48f49f585ce47ca4f8c44708ca54fc4ab49ab8b2e49924bcc5dd2fed24eec7f895512f255fc4fc990513e224ec4fa86930e921d8c4d588ed22d6570c4fe49558eba55aa49dc06b00d20194bd7849d127614c415a89ab07de255413783792bd6009a49dc34b2f7624eac82c06b00ce56b4ae754bfa97e1d8aab5c3bd2ad5640e0b6816b1d115ebe4d5806900ca0ae41a597aea9df01a403387370e5e0eda9bac03729de4dd2c80c06700ca04fc0ce58ff93560fbc4aa5491a92201cac7ec5d91f8d63ee1b0941ab1f350741689750a83b1af4a0e58f78d861c141814a0d8e9a2832a85c4e92a1550ce1869432b1e305acc7858af8d6e62ba9f1c0a727c5606e2e5981aa8431754a10446d8d9211b2c7ac6c72cdd466e103919aab930374ae455318d7654c2999c0db266562c62e298b0b05f172cc1746378d8e18daa3bc5c728ed581e2209606abcf0364af3558b80c2562a992c16f2649489e02f92269ea705b47a95353861e4d4aad8c05f2b6163ce02084290c8a159422852858cda4a14aae58f183c63e1aa5cc1712a1646a44728015000a52e2a74c08929d163be14a8684b1db1954ba79524b1d703f492c58e986425352c73c08502be0672c72c5dd23a9638e0b183b6876b0ed414f83bab1c361c4c3c58df8e621ccc08e58dd868e1b9c38858bdaee200bc09881b30aae62f2c6dc0ed015152ae06e94aab06f) (q (ReplayFast.packedGroup 6 0x5a4091873f0e821d0c03a87af0f6647fc40288430b465e143b188ef117a671c5c18b8516c604bc5c0965b07e2004c12b59c7823e670c2c28741090e30b40b499c500ea1ecc42185a32f0a048c3b188ed106e1ebc8ff87ad244a36140828153338e67260f78f86b38f0d541c781050259671604281231a6d670e09187270e56163c0c68e08b383039494359bf89825562112c77b0ee60894cd4c5f50c3d62ce39487793165644ecde99ad0e4e1cacc8980d4b34b048cb8d8169010a34dc01a80750f5a4894cd499bf334a077c0fb8f871b0966fe0b487730ef20d1c387832706560cb46f18dd70572385c9e1818d1b0966a60b48123010a34dc01a80750f6a209ccd4971b0dde047c3b987790332369c03399bf01aa0d1c6fb870f12060cb470b59bf823e05740cc599f8ee61de43869277335a1c9c395919d01aa2fbe285858a82c303443b9877909fe4672091d9ad0e7e1cf43a1812307222fb40b0994b17de667aca5c73f0e7a1d049b4416182c21dcc3bc83472eb71b9c3874161b35a0e445f699bb2eb65c6ccd299bd335a1c9c39580d13296047c3bd872d0e821d0c0b0858504020474bdf4161ae366694cde87270e561dec3a087430b1e07f40b097beb37b1c9c39581fb03ee163acd2d9ad334a0352cddd9ad33571dec3b997ff284a088c2f99542afff66b43bd87730c3e18942fa917297db1cfcbff859b3356515c5f68a99336f1a4c54d59ab8b36165cc9a8691151d5ffe39f87413366515cc9f86912ffe3322c9fcccb0b3a2a1a5f7cbef17461a3c5d659358b2e166c548575b8e7e1cf43a093690e7a1d0c5f7966517352fb6cd986950d222fb2549c5970b362a4a9b4ccd719c24b7e3478cdc97df1cfc39e999f024e2a9c3478a9c97db166c5504391b35a1cfc39487270e821cac24386830d1216442c58297065608142868167003a00ac06a8083093a126c95b847082471ca439392df0246121c14a868882474b7c39e874302460e44b9e8ba8872366b408f8c2d0722021439f874317da66cc2cb8bef17ff5d645cf4bef823e1dec3b987430d2a607467b83550452324c0cc861f0292343c2ec99aa97db1cb43b987410ef21d0ca2b83470e1e0c9c19683df17da30bc1f58b8297db165cbad8b9687231cfc39e874117ce2ffc5fa85970d2a2fbca2b8bfc8247047c61692df0e7a1d0c5f6812316920fbc5ea4123a5be64d4347872d0ee61cf43bc874302462dbc5d683470e1e0c9c19683df07d22d72091c08525be64d43479369024634843328d39065a66fa091c169006a01d43d988430b4615840918390a6d31dcc39e8779327d0e4604292df326a1a3c3b9873d0ef20e449b48dc7327f0cac18e870f2da54da613e866505720c847054391b26a18a4cdb83550ea2021496f99350d1e18a40b487270ee61cf43bc872b11d220e49b48391327e05243ee91a90b2247fc3d9935f00ea34ac690848d063a0c8c14f92771a4a348c17e8d1f05ba2cc29b4c3f7010a05a43338665070e66f40c699bb03ca66fc69c8e2d26d2038471d87d3091a3882cdfc72d0e7a0c9c1ef9688b3770c146d48d1d064201d4cdd8d94b37b0c146c38d19064201d46bb99bb8f6a038ccdcc82707de0cfacdbc3550ea21c9c39588e910720e3c0a4858f0bb20d543a8873d11d20fbc48291d5193964d639e873f0e86639eb6a8ba2985b0f0cc734bedb35a1cfc393872b0d221a4c6168597337266dc2c8858b0292057c2ec8bed28ae2fdc68483550f460ff46464bed8e7e1cb43b9877919e22fb41a383550e1e0c9c19683df19ea64d43d14c2d8e7e1cb43b987410ef21d0ccd98b81068e1c3c193832d07be0fac61659b9823e021439f872d0ee61de42b28597337233c493b8347091a1c3c6fe8327065a0f0c70683df326a33d2cdcc77b0ee608a40cc85850c3d66de39f8743172a515c5d052df810a667496f59b38e7e1d04cd999b58d261a5466959b38e7e1d04cd8ccd50d22336ab8dc7730ef214f4b8d59ab87fa1e8accec7270e5612142c584ff09394b7e04299ad023e66accce8485090266b42c292deb33b0214cd6811f0e4e1cac2c8858b093a057427f999cb35b1c9c395806700d6164296fc7270e56163c0ae811f0ef6035496f8085093e0354cd696bf335f1dec0ee59ad8e7e1d04029809d08e166aeb5f8198b33b5afc3bd81dd333a0352cd4c7730ef214b4386850b09390a4e1a382930571515e3bd87730ef2515acd3d8e90e19515e29c933728ae5142cd2c7270ee61de439580c7090a14b48ce858ab34714f438b59a1824e2a9accfc73d0e862a8c0938ba8b33b03cc076849caebb010cbae599b8d7a666631c86aeb32f026c181539d864a4e729e6c74127996656087802eb32751b4b3542cd859a0f92c70d8e1005d63a628698e8aca312c4b2858a78402629acc8c553312165a678a8033253164b657a8aef2cea2bc2c6dc3392b72095ac57c0e30dee65a2bb6c603043940be07280e1205d5c6602e80e3060e02faae2c3e506ea0da40a3523188420c2c91855a1805a009400f977ea52b4a5494555998eba556e0af8590a6071d04acc52898bba568291cc10503c65db28e0c5d5325921be21584a710de113a899c04731b5449e028941e8f4f165c3d3511fae320f9288bc639315d438e268804f283d438608681110b7d43761de93b8a1b71a3c366874d2381) (ReplayFast.packedGroup 6 0x297e8128f7f204619140ba8a5e803308d473d8f7d003265447eb4e7b81c23a649ea928f14be1eb4322922521fa537c7db4e759cfa39d473d99dd1d6e3a947444e7b9d623a947414e759d1a39ec73a89f11d2210841e98a56b3bb08d43228a5f1d3239cc72e8019811a017c084954d2352006274cce991d4b039c9ea4a5f94be0fac5204e7d9d5a3a2c7528e7d1d46398c74f8eab0c8a10840b98a6eb3b700b412498ad08e16766214947ab3af078c0aa561d89d25872ceac05908e1674e06c94fcb34b014c39f87413349674625f994d339f21f4ce6c86d094d669621a99a4b29b12fcca659cb862e1f12a49c0e52925671e71381211ac966b6cd686650cce38b2cd6cdd90cc63732933d2670a3d64be371992eb357218cad899a1802a11d2526c3e503fe0f7a525ca4b1499584e39b86a72c25663612896009f030fec1fe8bba9efb3e047be995181c64f52c16cbeb186a0fe4639575b8d6e6274bad45b5823a00ba269c4d30b6a65f24f2c54b2e99182e4f2860aafff17441149450ae0f1744a2856c7877a477ab59c465277d5a9e155849eacef0d2c38750f38d924602726c7330e6e1a0a724d0f31c920b7472650f385c20b8c7465093a126199c87956398e6658e2b32c8af1029550676a86451dc151ae434998c9fe70e1c7f946c58d8a1952a27c26730b94b5e361946aa2fb0bc418f83e503fe0352665c02f037a44f25f2c63300560b441b4941d26fe0f9428381bd09752de613382fc954b1dec3b9862493b71bdc6d3464b8c962e1a4ebc73d0e821d0c5d699a119c127363948727090e5c1a463c7730ef21c5a462c6911541225ec0e8b9f0d262e82325c44916f118b624285908ac303940718df087234b04342436d8a0a14343564253917a193a097c85f112104a6ba0847a8243048c08f877b0e7e1c9c3b9872b025e04842b2856104a6049c094836d0b2e18b41c88a8f0b16125c30d43918c5a048408f8123025e15942b08253024e04a41b685970ef61c9c3b9872b0b160e4424b861b024a2a42316c121023e048c09785650ac2094c093812906da17643168597024e15842b2864b112e1d1cc8a96a6912f1cfc1c88a988c971cfc3258a8f0e7e66b4b599457153518b6090811f024604bc2b2856104a6049c094836d0e7e2a7c1c8812515490db639f873d153a0db41c88aa30c5218b45538647117645ac44b85d92d422aa244bc73d0e7e2a74314864711762314393872b0b1611ccab48aa88c5b17f43bd8e1f0c5a07746d386050c0238e472184970926671c7158d371c621e4603a862fa5ae5f22316d71b337a08ba1b6c73d124e2a54a2b873d0e7e2a741298aa7322a237c1b6442d87de29d21b6c73d124e2a545548391335616945518305112e1b3441386f90df60fbc1f9827f81d60ce2129c73f0e4e1cf43a1872b2cca094c4b08ba31736515c1c88bad17522ec4314874d0d9a191c45d916b118a5a84ce6866e84a71d0c39f859b33962902090c12f02461cfc39e87410e8666b40908a3b170e2e042ce8b7f28ae0e445c48b8504a62e0a090c1210e7a1d0413f859d2d8d09fe097874104fd0486cd681210e8204bc1c88ccb02461d0439f8cc90c521cf4667874922f909fe1f78a68824304bc091873f0e7a1d04a2b8121150a2a2c5448391150e2a34129c629339e498a092c36f32a1048609781230e7e1cf43a083910242336466f99ab19c665441f98251161e1de41a182cb05f90486097839102de515c0918741085a04843a3926311da20dc0928be7289e31b2092c12324c623b48b5873f0e82049466a8be52b8631aa092c1230c5259da090c1250242048c39f873d0e82276c66b8ce10b3e33745f489d711220db43c8825304fe28321b6c6290e9a1b341b6864711762314b8e84310cdd10b63a0873d0c5a5b1a1b6c6290e9a10a42169569118e22f4474836d2cb518b60978391024a0484a2b81230ef61cfc39387730e821cac93188ed22d655046698cd5139e2734b5099cf0bb218bc316858b0c361e4424b885508a155060918741025e515c1c883f32a820fbc6365541a4c623d446587470e521d043bc8629339e2c2caa08473090a19bc36586af05965094bff55418e521c9c3bc872b0b1660b42ec85f30bda59e436586af283a0b2caa059cf91da45ac47a88cb0e4e1cacab496a1339b11cc2ec858aab671c9c39585f902ca163a325c6290e921d8cad988ef06da22f432559cb8e861cf452383912a7e290aaf2c23304af0c24142412f825e579412b59c5a5ae01d2b98d731172938deb338e371b41670e2fe8540b35f13acaac4e378c02181471b59a589aa11c2af2c1690246021469b803500ea1ecc40087ad10be047c0cc95e5333a1614715849b093a5f2426c99c51c61579672197af1b4d125e2468e1e84af04bc08f99ae825f0214cd28169023e1c9c3958229338604bc2c8818d1bfe349c01a80750f5a217cbe48e012bca1414a398257092d671e28284d533894ff606f97c909824ff2af2c77b2bc9095e3d6885f2f92047c12b8e01338b1dec39f8741086a554c23885b92f45095e3bd825709aa5796b0681da84af217cbe48e00825f670c08f8c2d335a02140b481230a12161409785651a6e00d403a87ad0f6a48944138e1f1b0a12347c399c91c7202e40568e1726ba535c72295e51bed04bece28035338a047c2438c2d334a))) (q (ReplayFast.packedGroup 6 0x33ea478c785120e23c41f68c3b187e5c0461e4acb95962b645908b1f16323a2c58d4a2394462b14569840315e9288ec528ad107f22b8a40ec57d0b0647aa104c1df03f607d449f85932722082425e82fd079e0dfc0e6881d1e06288c7418e491e0205d47524a239446392c78682e920c9288e7838e9f01b2288a725c0eb1c96288e73e8175251e1eb43d792250f760544002810901263be240ecb0d103a433c85990c71d563c3c869830b010e3a9a40ec81d248a288c0718ec8903b3ed4875881d1fdd288e075924493e319fc1958a2303f607d4799893f0b264e44732960314aa021417e8e99161a437c894907513e242ea74cd87b20e63a4e749982d1d1e16642cd8cfe9d1f3a8c5254a23887601a45118e9928b639ac7508e8e9d4f13accb44e998cfe0cacb018a55010a0bf424793bf203a402c81b902705ba2c32511c67f08760cac0348e99091e4efc75094a92c06007c0148247010a0decbbf995f14463a9c7af816b1f753a9e0bc81731e79288e17e84a12f7e06c4511987b20e63a965258e931d47613c53b4ea180d201f47354e998cfe10ec195806914aa516c7358e8f893e64e423185f90b252956b0182ba945f006435b8a2f27224c0c2c94a4b94962952727d0371cfe05d47c14a2f865619fc7278a2f003e0a6c1de816506b2516a517c32b0cfe006421d850b0d6e1a94727806930e628bcb018e8f06f53a5ec24988c9d2b45a45fd4e93b0923a4c1fd8f8107fa615a749d84b0b2e3a465e68403181d19ce31486729d1f142c00c82a3265e164ccc88e8d8bf2297a745c6912a1939b60ba817b02fa3cea517c743311256accc84a2780d2195caca84692c060a7c7364a2581c24922511ca25146228bc5119409144d3a0e74182e305ba3bca741cef105c23e3273ec05d1cfa3e8c7bb8fa91f5a3e841858089255539f607180e51f65398e69284211a51393e00c843b00d2393c10281fb0bf215f42c185930a624cbc15182a5033e127c2318e6b295200a48f598c90247357c0918e049c9f00642858e631c9e4cbc2c9999114bd2b5e1f48ad69ceb2b9c575859715e52c365828b0c9c9755847254e4f8546393c0b28e65b272516a727c2a50032142c383849f05460a7419586a503be01a4a54801f0052091cced84bd09aa393c0ae96bf033d393e0a38e651c9e399e2c08e558b121cea727ce4f1eba3b7472a8f4b1eaa3cf407282e302ea53f2727ce4f1e1242e485e8ea1007617fccd74e4f9cea3aec75c8e8f1cce393c75f83110082017c17180df09d649ca73ac03502f601d43d687af244a1eec7c38ef51f1e0b8c46c4e659abe048e0918e089cc7006421d867f06561bbc73185930a624cbc14e82a3054a3992739c5d709c5399625e8069093e13542318e65053639b60b28e6bb0e2516a732c0291cca63240ae8221033d399679190bb1ebe00ec75e80d9331e1ebc3db87bb110a02541719085210e13ac28f4e638aa6297a72fc1652a69297e2e598848fb70fbc1f983eb15a516d62eb84dc887f588c52b83ef146909261248f6b09863b9a124c4c5097e3b9200cc6b70cfe0cac03486ef00321c1438186b30e6a1cdc397824905360e0c0b2945b076a0a9c17e8e85087e16d473e8a5f20c63e5483c906d0b1e420c10081750fb63f7a52fc1df006e01cc52f87ad249e489472f947f1f4e39d4a6f954d03ea3f9a72fd02d03f6465a2dacea71cd6399474a443f887e1cbc39b873503be023472f85b51cc6017c7328ead1d3e3aa475184e701d60c2c2c78eab2bfe491c0fd82010c0a04247394e65846a3994736954d0fba4904a3f8eaf062239e61e982c69ccb08048cb4e639cca398a2dac08d03be030c01b85b501ca139c03992990f6e221428f84bd098239e4183830b1e16202c8614e799cf2202c857831121cd39e678383111e2516d673c80e31e2a43bc81781cd00a6070c2da4e79806e01cc73c93d51d060c448744e798f6a209c3d6922503be39e485890c51f5207ec10089032a9a3f52741c03700e61eb492781df046a3a0c9ea82c7040260ca72fce5f29c23a347458f9720ca41ec837858f210a08040ba87db1fc13a2e04684e71d153a36746905d0616417a746c307062241a2745c05d03be030c05f9299255246a40188005006612f405481571de1397e04681df01863a347458e5f1d2e3a4c183805f09ce03ac95491f1097a202c7244e85888e127a741c05d00e64f543d690fb21d20c44a734e79811a42c486890c501c613c418592989cef0394941994c9cdb39dc73c93d49ccb39944f88e6c9cfb038c07290f49ceb408452f8ea693e303ac9ea401983be19fc19586ef26fe1acc39a87370e5e092414d838302ca516c1da82a307860ef41538717091a163c0fd820107ce00644f88e7520223a5401c8e7c9ceb011473a8ea71d663a947424e7594be40847be9051207e3f6481681750fb5297e07080730f5a493c9128e7b1f6251fc7d349f1a0fe3b1452f904a803339d400c89f114be407cca8902a94bf00dc07080730f5a493c9128e7b1f5e51fc7d249f1a0d6403c83090771f263f744f887da803300e400c8a5f1cfa40247e98f7d2026038c0ba93169cfb038403987ad0f6a48944138e7b1f1a240c7c84a5fa0ba419c8038f8b1fb6039c0be9316803300e400c8a5f01c201cc3d687b5244a209c73d8fa112063e8a73dc17102a9) (q (ReplayFast.packedGroup 6 0x3b6480980d525fe07e40fa996ca027403c76b8eed06423b6c07586f71d7608dc1878ee11daa550402282dd1e1656e412c500fa01e40467748eed0926123c7738f0d1dc5403e7768ed71dde404475d900ea0233bb43798f14a01f3b54aa0995aa01710acc8650098a1603d40329533064e3b7c06a92ff062a07ec0fa8ecf1dd60e1ca4a96610fc647ecae38fa2a00f199c3328ee3266a3bba145c1ef00be0e1c803923d248e4934009828aa00f003400795789d7b1bd4075830506520c9476b8ed91d7a3b5491f91b31e153fbe04582372ac93f8637a968c9fbf078c0f283ab9d9e0eac76f4fdd8cfe3b8c77680d7018e030c0628fdd1c8e03e407a8f911dce3b4c76d86f7060e0b7419e8829110a58747744fdd81ae00dc03987ad249e3f74a3f8eda9fbb03fc7738fdd09d213b4771867f1ddd3f7607f8ee7006e197c7ee83931dc53f7607d8ed301fe3b9c01b8f230cbe1eb43db9219110a3f7476b867f1dde3bb437895fb1dd13f7611a830f0509399607b8e47006e03ec76980ff1dce035c06281e302e2399476b8fdd103a0a6c1c18071240a39ea7eec0d701ee391c07d8ed302e2078c02e928b0f5a1ec49128f8d02aa3b7c1c1936c903b34ec27484eb1dc620747754e65811605c40f1830f277a488cad4838309d613b476f8e651dd53f6e0b481711fb3059c7674fd7860e0b74993926c9eab07c40f681e71d9e3b4476993e71eaa391a7e9c3291a7600a408c8fd30e7661e43ac829a9fa700a419486771e020a6a7dbc85f1e0245dc8b08ee30cbe11ea7d9c0e30f5a21ec947817d1da63e7427585ff0f953ec6275929e9f5f035c7738f9d01f23b4c7d6ce471dd205f49474fa989da3b9a7d3c3db27393e9676e829f1da93e8e75d8ed49f43005400b81510fc20a127cbc86510ce46a48fd815100260a127cac87f10f61f7cc494f939eba0a1a7c8c06525c93e3e0f2830b11713e36045831124793e2e0c68edc9eff480c1444f7d86120c3c76d92c91db13dde98d94889ed701a469d928b00e23b54018823d007200bc98d8ee09ebf3b741cf8ece9ebb199c7764f559db603ac01b80730f5a217c74f8eef0a0e5f247724f4b81ea3e747238f3d806e3c8a79dc03727f53ce62768eee9e67004c1414f2381ca01ca786c0f500ca13a40318f23002210bc7728f331e1a141c79c86671dae0cac06a81df03f607e47758edf0bfe57fc78a4f3989d211ea791cf231e673bbc3118f149e4713a423a8f0d81ea01942748867247647ec43f8f231e263b6c78687ca9e4748ec43f84e90a1a3bac2ff87cb1e2b3b6c789c2af1db91f2e07587ca9e1b17fc77581fb01aa0c14193832b1db23b5c11b866705093c2e16e833c9e130e7c76e4f078cc65504a3d97250d2d3c061cc8edc9df3022cade4ef59db2497c7684ebd9de23af2779c0172ab93bc607583172ca93a2e0568665247e205442586db87ee1bcc332830927021b6c27b84ed09f23b8c7738eeb00d6081c74582371db20c949fa98ff1da6391c778939905113a2e3798665061246d4142924d10463a2a778c815243222bc3d68699251e05f44804ec98de619941848ec5001e4e241424ec5861201843e688ab0db93afe3328eaf33953af67238ebb855a3b72759c6f30cca02ec0ef83091dce188c771806b0a063aec75e8edf1d66528c76c9389247d3af60f981eb1dd616e47684ebb8de6164c25e851f270222ac4414eb39dce188c771850300d63acc76881e903da3b3c75bc5851dd53ace2dc8eeb03e2079c7678ed3018a5afcb058edc9d633b4c08081e527263b7a757c003001e4f12756c08d09ce1f12755c1ef1d5316147674ea7a51e391a752cecf296e4afa40fc4bd103e3b7c0f58ed10456583240fc0ad0172077c9c184170dde1aa41e8851f1db24f1c43e46238c46207ca194ea388423b7a40fc623061a1bd407595e28c470c3440f886b0c453a7e76d830d01d6595476b8e9f1d430a7c76e4e9f9db60c3437a80eb1daa00dc0398e998f6a209c19e8e8b87e20cfa73ece7d1da64c3c0c681131da207ac76f8e83a6da521a73ec1df03c2079c0f28ed11dd63b7c7a38169031e16147238ee31c9648ec3d892a49c97495476c881b1c963b5c194829f05463b5476d8411046a0b741e8926c9c97161492a8ed91dc63d1c0c78e4702d2392c732d35d1ddd392e94294af00124fa2724d55d1dc5332637886f31dce3b6c18f88e6977f19b421484f708f92de6917842103ca55ea590c2f724b52c7eaa69281294d082604d81dc803301a4240820900321cd42a9855722b2164c58f828f005d2c7e298846300fa127a00cc019040e397c1044a15b0d20fa450a4af387d6302a569c59b0b3a332255dcaf307d22b82517c6c306962de2513cc810b2e31aa4f8c7db07da0fc45a648f187de2aea104c01903fe52a412392d0803319fc19586ef003210ecbee86b70d4a289c51787730eee1e343828703041205942c0858923d652a2104c50b0d4a10ec4f882090eba0e5439d9879332201a414782a7005e118c24f42098cfe27c414f82fd08761b2c03494a9003e08c412382a72efe082440e849f088e23c45698ae3163254fcc464b19a23a313c1fc8c0095c72fec64883f918912b4ec248acb2a7e2b465688bcf08063042568c3fd07f62ef2565d11d07fa0fec5df48f1a08a2b2c5688f3911e12b4667f8cf52a7e) (ReplayFast.packedGroup 6 0x39f41cd8edea18b079c7d8502f8cca0c5c1428815110a212c81750bd89da13dc77388e71dc542ee0b881e3000a01ba859c1ef00be23f43d6800d11720c54185904b1dad42be01b9087853a3b5283fc4ed063248f2758c8691dc23aa4c838ee29d5318144128eeb09d63a8e3e58eec904b181477687cb09da3bbc105850f00d60cbc4128eb11d452096776806b104a3b7c0419392904b1bdc30288fd0842240c41288012b6a3aa2751c20b0a1e0cbc723810102fa4e4c751924aa0f7142c124907986423e4283bc32124b14196070903f82fa01c2786c313058539e6ad8847493eb13b40f1805f11fa18143788f950a410cfe8fd8714849339e477388fd049213ac775833f20f6391a19fcee9067e3b5c73c8ee7049213ac77582071dbe0814767838703f63b4c100949511fa18140b9907925a5092673c8ee711fa3c3476982491dbe080c0ff82071d9e5254775906d24d23ba2124ce791dce23f4124903f1c8e41947868ed3067e3b5c03081df062a02fc40090771d9e0814775860320f227d410f507988423c5283bc33f1dae39e477388fd20ca077c18a9228a0db05cc77450659cf23b9c47e833f1dae022405a8ed103fa07fc767828b1dbd40fe7868ed31cf23b9c47e833f1dae40fc0448003001a3b440fe81ff1d9e3b7c0b8931d27b940fe73c8ee711fa092419f8ed703be43143e24f0d9cf23b9c47e8249067e3b5c0ef8f0d03ea07e47238ed125863b7a47ec0e501d24192124c8fd1dc639e4773833f1dae40fc723900f1da6123c7768ee11dd219943028eef1e2623f47718e791dce0cfc76b806103be092483680bf1172215c43d851d097a164c2d385f90bca3baa836c33f21663b5a124ce791dce3b94124842b20c3673c28e503fa0c20cfc76b831505023b7c85e90c3207d418683090bb000642ba789c08b011a41e476c48fd9cf23b9c27488fd1d9e07f4768808903be0cfc76b806103ee3b4c07482031dbe0c5491e923b040a3bac06880cf1f621bbc23d94af0cbe1bb477748fd9dd239e477384e9067e3b5c7898ed31e1a07d40fc8e471da23b7c07288fc9e2739e477381df02e63c4c3ef87ff22813c4e0b9833f1dae675c83b907e9cf341b476d8e791e26391a836ceed1cf2391c8078ed3067e3b5c0ef830901ce12442498ee31dc2199c21493ff210e205443484789cf33bb419f8ed71cf2038476981f703ea07e47678ed11dbe0e1c830906d24de46a400390b98f6601d273cce79067e3b5c0ef90b91dc6199c9ff90c5862a3b7c85e90772187481494750bd83f2080c76981711d9d42ee19f8ed720f642ec77550b9a1723b94046833f1dae41ec7758e7920c242ee94787ad0f624894a7290771dbd42e619f8ed71cf2077c2468ee100723afc77790af21670c3c858c6a91db142be830833f1dae01840ef922101123b440fe81ff215d3afe18b8ebe9cf342c477780b11cf21eb4830928ea0f70cfc76b81df040a081c0fd8ecf20f63b7a858c0b1017a0cfc76b81df09f23bac1028207215f3a9476f5087817a0cfc76b866709ea0a247758205040e3b3c83fc3871dbd41e63548ee49cf3489492780b1067e3b5c0ef90791dbe39e4775820503f63b3c83dd6351da541e60fc820303fe3b4c767949511c939e605880bd067e3b5c0ef84f11dca3a940fe8ed10d523b6411b8e78a0e752dc723433fa0be4184825833f20df039c07190659da6403c723433fa0e6077c76e82a7053e391c7768ed500ba41bc83287b51dd6209c83c8edf0616539c772833f1d9e07dc76984212c52401c76c86a91ddd0cfe76e82a720f23bb48328eeb20e6489419f8ed303ea5254af45079a0e6489483bc1df040607fc767949502a141ce3d6906f20bd401e1869006a0df01dc825506d83ee07d4767921d1da140fe0fc820303fe3b4c81f8ecea0d73c0476f506981ca13ac94c50678fca21a423d5065840a081c0fd8ecf067e3b4a4facee920c2391c0ef900f1da605cc7678edd03fa0a9c15782ad1da23b5c76d8ed50112018418a842101ce27d2831c85710c9418677494b702fa07dc769505fa012391a825d0451db50cfe822833ea07f4ac4768433fa0963bbc72380e11dbe077c06880cf1db60c2c210905d070648cc407882727e648bc19f83d105b61bbc8bf86ed1db219fc1e98ee332de3b4481f82011dd541767238edf08420c2c0708ea11daa00dc94a82dd1db245dc8b08ee30cbe1aa49fd8ee4a097391c0708edf208a3b6c379890310463a843d8928b1da941161518edca07f03840ef84f50f920c2c14e8edaa00f1bcc19f4e8b80d60354a518329063e3b6476b8edb011608dc80380e31d165592817c31709ca142427e85030dc23bac7738ee501ca3ab42f08520a05b198cce2847aa057039494c4e6586263bbc1838edb1fba3992813c0bd015e0c1421790270cbe580c76a80372b1e01ca813c0af27f600dc7d242878cce0a1a812c5150435408644287e4a03f03ec97f501d89ce404e21584a69e0f3b842148f06a0230a9476d86231dd9403e7869009854e3b72786cf0d1dd13fce07586f732993c368078ed71dda03d403290111dc23c34773850120123b8c21490131db254cc1938edf27ea4bfc7758ecf09ea3fca809ced71dda4024771866720223b8491f881510d258aa804cf0d09223b9a786d011201e3b5c77680f500ca3c34771850b2012))))) (q (q (q (ReplayFast.packedGroup 6 0x3bbc1958ed702263b441968edf064e3b641e9823720d64f2a1f3c4a910323b6c18d831d1db23b5c741880d07ce197c91f43e79d06203425488191db60c7476b831b1db208dc72484a910323b6c18e8ed702263b4418f8edf06363b641e9811507ce462c7758eed0f0219946274e8382263b4425488191db60c7c76f831b1db20f4c18e8ed7046e41ac9e348199d063b5c40c8e4700ba044c76884a906523b7c1918ed920de040c86892129033044c76884a91d063b5c1948edf06463b641e98edf201e3b4c210906f10320a8476a4eb39d7e3bb2741d0d111fe41bc7648eec91ff12a406980c502263b448358023015a02ec0f681e103d63bac7698edf2726403c1948eef1c8e3b5c47f96551dc523fe12486819d163bb2254c02304921a0476b84a901aa035c7418eef11fe3b947d78ed301fa407c76d8ec51d663bb2762c023049212a406a8faf1da63e747418eef203e3b6c37a84ed01ae1a0476b81131da2022487d8ec49f5f418c7718e831dde3ebc27c8eb6a1f73a0c777868121ce3b5a7d7c1131da207843408ed71d063bbc87386811dae01840898ed1011241ac01182490952035406b87cd1156418c7718e831dde3ebc76f86dd19923bb2831ce831dde008c12484a901aa035c3408ed702263b44835866d09ee418c76981e127fd418e06b8ef3a01e595472348ff9d063bbc2798023049212a406a80d71f5e3b7c3408ed700c2044c7688089022a41ac08188ff1dc6058c8c5841b1dd60f440f692152a9d23fe7418eef0d023b5c33688fe9d0709247d78edf0226045c08a8d3b1d061cec0b196129d0709247d78edf075e106247fc023049212a406a80d70d023b5c0898ed120d613bc9ff81e11da6403c23b8e46895312a408988fd1dce23fc72380e301c23b6c76981590a56598a47fd00f03a912a62728faf1dbe41ac2548edd073639f2254c4e50d023b5c03081131da2022483587cd247a1f3c8fd923b10e223fc77784a90a063b8c3368ef309ca11f2254c1131da2022483584e50d023b5c03087cf10e223fc7d78edf1dca3bbc272808920d601843e78871247a1ec491d84a90b563bac28494eb1dc512a627284a9085e10ac7718ee1091e391c741928e91ff1394285850d0a0e3b8c7758ee50b5623fa7d7d0631f5e43a40898ed10d023b5c08a811721f6018469d85870e761a9c88e4fafa0c643a40898ed1011241ac0f586811dae018408a811721f61f3c4388faf0fea040c69d8eeb232e3b942d5954f07a63b64353873b095210bc2c48ee2a32f3b4403086a9223b494476c50fb9a7643ec77584f509e23b8c7728e558d4a395287dcd3b0b0a3b8c87d84ef1dc943ee35285870e753ebe83190e902263b440f586811dae0184044906b004609243d980bf09ca035487d8eeb1f5e13a42c28ee29f5f418c3d981131da207ac044906b0d023b5c03090e9017e008c12484e51f5e035287dc4eb1f5d43a6011824901ae23f406a85011dcd418e0898ed10d023b5c01182491dde43a406b88fd01aa3b9c27e84ff09f63b8c7758ee50b5653b483185eaa1d33bbc0898ed103d61a0476b8061011241ac86880bf247a215c91d90e91dc619b4cac847ca1d3044c76881eb004609242c28eeb1dd21e042f594dd0b4e16ac7738ee5256e164a873c6651dd9434608a811309f213dc775918b1dc51a0678486809e7700dc94c47998cc63bb2340c117022a00a469d829b0f323b8c33cc6790d021cea3cccd3b022e0454014829b21a63bbc32f81131da241ac23990d12012391c873879903da3bac28284ff1dca3b9c79d8e9ea1cf13dc47e8ee709f613fc7728eeb085e16ac96347999a76434c8048e471dde13dc32f80890f31434669d8117022a00a414d90d31dde008c12480d521a2391c80880f91dcd4346011824901aa035c69d8117022a00a414d90d31dde13dc32f81131da2022483587990046092406a81ed03c23bac7698f9d29aa3a7a835c0291a760c1486890e71dde41ac14d90e91d9e045408b90d2a1d30c14011824921ce3bbc01490d120d60a6c37480d50cbe43a477180bd0172040c87d80831c8e05440b8847b1dba3b4c434829f0f6e3d2c76a50fb860a00a4868906b0536197c8748ee3017a419a835d0d1208a3b6c185906a9e773b8c14d829d0cbe5d5c76a8f3b1c8d43a68688d3b21d23b9487a90e71ddd43d601494a90d4a6192873d0e721a143a686890e920d60d9469d831906223bbc76c86a730f143be1ed8ed0a1d7008c07c92f0a1d312848688305005600740118029049234ec14d94a90c724fb43408eef28761ad435d86bd1dda0c6418682d91dbe3b6cbb88cc911ce0a74152873b1dce3b547239165006e39dc2388ee0a1cf0c3482550df82ae46acbe450d38cee6352868ced7061e3b6418a8edf21a60f6c0158023003a5dc418b8eef005234ec35390d11dd6155cb4b85870239434676b830f1db20c5c77786a91dca0c5476f90d307b63b441e883091db6092418290d11f22391c01194d71da602f408185ab2a9e1fcc3fc87b110e212a400490651dd1434e76b8249062a3b7c187921f1db1434676b83151dbe0c141248417062e3bbc2838ee50a163b8c217850d1dd60c3c76c83151dbe02f408183d107b63b442d5954f0ff221c42544f7d862e3bbc12485011ef93a0e0b48ee9296e05f476e8ed307363a0a863c0b903e6) (q (ReplayFast.packedGroup 6 0x104477586751da2046c08c81171d9e41ac08180291a7612a43cc8eef21a63c4c14d8383248e07bc7e98ede8f331e643e28e47000e3b8c8228e9e8f8b001c8088ee28f33104477584a9022e3b3c01182491dce4fd427f8ed301aa078c07c8e4702e2001c771906b0f9112a6011824901ae23f406a84ff1dcd10462088ed7095241bc82544a98cea3b443cc84a9070600a42088ed706520a6c92f8ed90116197c08b8ecf03e2001c771805f20d649e2254c4111dae1e6419481171d9e07c40038ee30cea3b4408d811920d6040c0148d3b2cc21f9443484a9248e022c04680111db23b9423e865f05361aac1d6873a8953001c77190e909511e662088ed7000e3b8c01182490f8a1f8406b88fd20de3b9c76d9077063a12a6777879909511f8676f87e1000e3b8c08181171d9e1f14b3087e510d21f7c2088ed703e219d4768811900be41ac01492471f1a004476c847d0646197ca2d829a8fc31f140038ee30206045c76796610fca21a42088ed703e241ac1518edb08ea41bc00892468f8b104476b81171d9e07c40038ee320d60e0c8228edb1dba41bc153829f1c8e3b5401b80730f6e395494c88690cbe569a208c7c51db6001c77188fb1dde19b43f081171d9e09247248cc909520e0c1c384111dbd1f8608b8ecf02060c6c18f8ed91dbe0e1c3f096609c9319d40d98ed09993001c77188fb1dde19b408b8ecf03e241ac9ff48fb8f8a3b6c08b8ecf03e219d4768906b0206092419090e91e26491c1c183871dbe06cc20847c5822e3b3c0f880071dc61f14723900f1da6574477648198cda4ffa3e2d06f022e3b3c0f880071dc641ac9ff866d1dde3c4c08b8ecf20d607c433dc103296e218a33ac1170346637c00399228953001c77181171d9e040c011824901ae23f406a8ee709fe13ec77588fb1dc9001e08b8ecf00be41ac69d80070952197c40c86751dae19fc7778eed0cf63b4404481e90f8a1f3441388ab19923b7c8228edb0de6401c1fe86e09993045c767805f103234ec25486751dae19ec76881e920d602243e287cd11563bb433f8eef0cbe092466486dc8f8b12a433a8ed7052a008c12480d711fa035427e8ee68cf7046408d86788ceb19d472384a90cbe001c1c181171d9e0e1c33d8edf015a07a40a68ed124be3b649a3923e8cf7045c7678007070e3b7c83584a90cbe206433a8e470cf60e0c12487c51db6239c77388fd1df2392476c47c58cea391c40c84a90cbe41ac8378eaf0f89392692f8ed101121f1233dc31f064a3b6c76c906f1df119d600381171d9e3b1475482490952206408b8ecf201e3b4c0f18e4921d63b9c47e865f1a763b7415782ad1db63b54776959d1d9202247778ed10cf619d48e54e498cbe0c7c14a83251db63b5c76c906f1fdd206640c8e47000e045c7678e491d8b3b7c1c38ea9a0123b5a724c8191c8e13940118249010603541968eef09223ea240cc117296e2064058928e93f74d7476f4819820602ec08b8ecf0f5a48940a84715822e3b3c01182491c9112a608b8ecf02061c5477384911c8e52dc25480bb01620544902881889531c5477384911c8e12347708039022e52dc767810309523bac0f88151235242e2254c7151dce12a400381171d9e008c12489fb1db639269ca80ff1dbe4b041c38ed693f712a438a8ee70922391c77681171d9e008c124906f1c92078c0f78ed31dbe3e749c98e8b1ddd1c5625480070706045c767906b004627ec77587151c8e52dc75481e303de07a47698edf1da2535c76d8fa71d8a3b6273bc03911fa39dc28f8ee5097a551a762ce4711fa3bb494786f70f6a209caf198ae9d53045c38a8e47296e23f4767810313eb430c0a847159dd2045c767906b0206403c38a8ed31dda078c4fa81511dde1f9483d88851d523b6a4fdc8fd0a1e155c08b8ecf00be41ac08185d903e213ac7248e47201e1c547698eed1dd2163c30e88631f2a32ec300875507961a4c4fd4e49822e3b3c83581031d8a054472488629d8b045ca5b4eb187b63b6272ad06b22c23b6404592988953045c767906b02061394284850309fa3bac7728ee703e2023447e886302a739547674007822e3b3c8358103000e1394284850309fa3bac7728ee703e2023447e9246800f045c0a991a90f663ac472380071dae12a476d94b71d7f41bc9474819891a52dc9438ee08953092469d84a9063a239c85e88191dcd001e7588e4702a646a43d987e323f641ac74180071db602c42544eb182a61f94442900f0922123c7698ee71dd23ac476d84a920f63ce2003d06b000e01ca741d3ef000f001c1414153822e3b3c74181e31da6403c0a98e468d031a047774153822e3b3c08194b702a53a0e08b8ecf0206053c72ad0730e2b403c8368ed28953045c767805f20d6040c72a8321063a0c7c18d8eef1dae3b7c76c81ef011612a491e88fd1dce3bb4332871523f612443f18e47296e4f723f0c7e10e29395608b8ecf20d6040c011824901aa3e4406b80fb1c8e3b4c0b881e3029e489c724d1a90006527a47fd0451dad20662738eef21ea3b92254c7df02ad0f9e1c38282822f41ac0818d3b0226045408b8ed1011212a447f83e71dde0c84196832706563b6c76f8ed91dae41bc1e9806110323b8c2c28eeb1caa3b94aa784f12429206625483e71dde0cac76b8819064e3b6411b906b1eba0a1240cc4a907ce) (ReplayFast.packedGroup 6 0x12a40aac38302a912a606b80c509520a6c8b0881d1db23e74b148ed28fc3031414f8ed504920e6414d916104623f5c76c47c59f4a1e6601b83a981ae01ca123c24707520a6a38ac30920de001c12487b1249a4a3c7418169296e0e0c0b346db9d9e07bc752467582fa4f7a2f5c0e11da63e2c8378edb11fa3b9c124806d0816019c0708ed3203e45ccc1f447da96e3b3c8378edb11fa3b9c124806d0816239c77180b1015a02bc2f58eeb25de01a476b86671f423e5c23e45eba96e3b3c8378edb11fa3b9c124806d0816239c77180b10bd619d423d80690cce3b5a2f5c86510d246a43db93c12bd1102e8378edb06420c7418d8eef1dae3b64332923f102a21a420594af1dc5102e723906f1db60c7476b83211dde199418d8ed9247e204442b8847063e3b7c0708ed30db63e2c144c0070492059c2c283831dd61e0495185eb08160f442d382888db73b3ca5b906f1db60c7476b831f1dbe0e1c1908eef0cca0c6c76c923f24321eb440891a9015a4f040a746758492035c47e8ee720de3b6c83b8eef11ce035477184fb28f610bc77244a980ba4584b018ed91daa022c18880372441106ea13828b8d7a0c0a144c1bf1da106ae2468ee11c8e0174035800704923b5c7be81ab1dca0a2477781571db60ae49f887ad2432106c76f828b1da642b476c92cd07060e1c9878ece851741bc02e81e505163adc752441b849201ac0ab8edb20de13f419698eb01aa3b4c29e828b1dd6121c9c1428b83ce539a144c1ab1dca01ac76b8f7d1c8e1234770803909fa143c12484f30512035447380d71f3a0ae40398eb31da61ec40f281e703c6078476f8eeb1d9e3b441cd8e4a85133bb476b866509e610ac7238039049203147458edf05163b6418d8edb057241bc9f88eb30f5a07bc90c8ecf05120e0c73e428b849208dc91f880d2432490443687ad058e597c03a83d107a6169ca5b91f51da106ae0358ed71efa391c2468ee100723ba4776824903563bbc332828b018a106c76d831b063e3b6476f923f1022486442b87ad20ca01cc03a8ed3015a02c40b493b3045e3bac2fe87810bd1106e7768e4720de4fc437987b5104e578c803428b891a3b8401c8eed09fa01ac287824901aa239c06b8f9d1db601cc76986f30f5a1ed443588270db6240c76f41ab80d612347708e4709fa09240ab8edb27e21eb490c81ab01aa14f43548ed9247e197c37641ab9c8e1234770824900d6055c76d93f10f5a48643d8906f065a0c9c76f8ed901164b341c38ecf0b0a3baca728e4701621234770803900e61ecc40087ad243202ec05e8ee900d6001c12484f91dde055c76d81ab1d423b5c15c828b065a0c9c76f8ed91d4a4b341c1930f02ce3b4c0b4833f8c02108410f428b849201ac27c8eef02ae3b6c2788ee501621234770803900e61ecc40087ad01763ba4c758ed302fa1804354821f1db210849a98ede835701ac0ab84fd056a0cac33f81ab01a9055e07f9076822f3b4c7238171016202ec05e811700d23b5c0ab8edf26ba0e0c9034157816202ec034811bab523b5a08bc249022e0c8497741179da6391c76d811702e202c405d84e5049203540ab8ed702363b7c210833f07060a2c2fe92d3043e3ba400284118ffe1ec4832428b87063b4c2108e47022e02ec27282491a7617ec1458ed11cf61f8c40793131db21a9ca9c83951db90cfe723817120b90a2e272960d1dca13bc771867f035714f4376411b9da6391c0ab8ed709ca092408b80d50356046cb068ee509de3b8c33f853d2685046e1248117292a3b4408d83d11e02106a0d5c24922e5055e46d95cb070627ea08dc0bb2c4e169c0d588e4822f0cac1968ed72b963b7a003c02b000e3b8c33a8ed1022e139427a84ef09d23bac7728ee70b7212ec297960c822f19d476881171d9e41ac081802304921044775815705163bbc789850d01aa046c7738f9d260a03e47698edb1c8e05c4af8411b82ae104477584a902363b5c0038ee3022e3b3c835833f1da6078c33dcf5d27fd0cfe0ab828b1dde3c4c2088eeb0952046c76b80071dc6045c767805f20d6008c80798e91c8e3b6c94b833f10ce21a48fd87b71d060534947433f800e3b8c08d8ed700460a2c77784111dd663a476d900f1c8e58cc32f81171d9e41ac02f815709523c4c94b82490a1a035433a8ed100565f2423a8ee5002e16e440f84ba8517055c2088eeb000e3b8c08d8ed70cda12a408b8ecf20d64ffc0f18ef31da5055e08d8ed7000e3b8c08b8ecf20d619ec0ab87991dde19b41458edf063e0c9476d8ed91d7a48fc773881510d253b45df8ee523063b820abc0d302363b5c2088eeb000e3b8c08b8ecf020602b447e906f1dce3b6c38a83210636055c7778ed90fc619b419f479982363b5c08b8ecf20d6040c19683271dbe3b640f7838725b519ee08d8ed708223bac33a8ed1022e3b3c83581030b723b94046867b0f323bbc1968edf03de4aea3ccc6751da2104477585b91dca169c08d8ed7000e3b8c33694f28cf7034c2088eeb022e3b3c08180ad11fa41bc7738edb0e2a055c3ee886d0f31046e08d83231db2022c835831d1db641bc08b8ecf00be0ca476f81ef247a1f7c081867b1da6218c472996b054e391a3ccc6751da2001c77185a70b725974772467ba01e391c08d831d1db641bc08b8ecf06523b7c0f783231db2022c835867a8237))) (q (ReplayFast.packedGroup 6 0x3b8c1d58ed7046e209472385851dd23bac2ff871510fe3a8a40fc85708ee207c771485790ce3b6419f84771dc601ac11b83ab1dae0c244128e4720de01741248857247a0234772850301aa0c9c77788830cbe3aba441c3ab1dae439c1e54867867e08dc1d58ed706122094723906f00ba022c91e8857904a391c11b83ab0e2a3b5a311c0391e45100619f84771dc601ac11b83ab1dae0c244128e4720de017412484fd080203541938ed90116215c91e87b10c45215e20084771dc601ac27e824901aa0cb476f881f83e63aac775481983c63b4a200ceef08ee3b8c27e833f046e0eac76b8309104a391c83782490e2a3acc776882311aa1bcc3328e8b200e1b842008ede9023001c124816902ce0e5c76e433f88ee3b8c035823707563b5c18488251c8e41bc12484e5067e1b6ca5b8edf29463b644088ee710323bbc2468ee1007201c43d68eed24322076332923e90232044775823707563b5c184906f104a391c19f86db1dbe11dc771806b09da4e4c777481990223bac11b83ab1dae0c2483788251c8e0cfc36d8edf08ee3b8c0359392902308dc1d58ed7061241bc4128e47067e1b6c76f84771dc601ac12484eb09f213c47738eef1dca0cb4916433f88ee3b8c03588251c8e08dc1d58ed7000e092419f81670706161477584eb09f213c47738eef1dca48b41938ed9259a48643d68623a7e21234770433f817611dc77188251c8e08dc1d58ed720de05a42c28ee91dd613ac27c8ee71dde4c4438a8edf0ffe3b740c6833f1da511de23b80bb0c4511de1d58ed71eba08dc18488251c8e41bc23b414d8706001c1248169029a3f62311c81100ce206427786231dc9206611b83ab1dae0c24837867a8c47188c7738249245a08dc1d58ed706122094723906f2caa3bbc77683270cce3b6491f8815243221a43d6847900124fba408c23707563b5c184906f10223bbc27b8818902308dc1d58ed706122094723906f1dda199c91a8ee50d523b6491f92190f5a52dc9474623846e0eac76b8309104a391c83784e91eba11da1d5c3ab06463b641958eef046e41bc77686f31d424f5476a43ab80d209241d58ee7245a3b9440886231dc520461d58ee700d20924978462387563b9c03482490c464bb4775462387563b9c0348eed09de08dc83788251c8e092406a85011dde198c18692350917204476e43ab80d208dc19788251c8e092477680d50916207477186231dde207c286850705363bac772838307563d7c86f97c9000a21a43db8f2289173bb442b848b1dc5215e32f84e5104a391c11b86f720de09243118eef0a1a141c7758ee5255a48ec434887f0f6e1f2c65d928f0bfa3b4c0b4822e908f0c1c7854811a18e07c476742379db608dc776480990a6129a2f5cfdb1da511f62ff93ab1e45102e11980371e46096440487b4846f23fc11b82490cca199c7778ee305130c849744237904a391c11b806700d201ac23e8ed71dc63b741548ed5046600dc03987ad10be486414280bd08f50a1e01b92a0846f23fc1438eef104a391c1248317046e4b1406a8ed908160c7c91f8edf1022486442388570f5a0a2477184f708ed0a264128e47251e05a414494b6846f0c5c4128e470492034c27285eb08ee3b8c47385090a063b9c7758ee50de23ab481781ed03e608dc7688edf1db20f6ca6882331da917ae4128e470bd611f2143c8251c8e09240ab83211dce035447e84e50a16141c2868ee31dca3bac956808d10ce48ec8fd93fb006e3b5414e8ed7104a391c12494e5050e4e6476f48259e2a3aec4728eef00ca209477380f90492220c27e80d51daa3aa477686f3060a41bc8078ed30cca08cc14291b5249a0b744118ed912060c9476f48e580ca209477380f90492220c27e80d520de0cbc8078ed3064e0cb476f84211d7665ba441c8251dce03e48078ed300ca0924771888311ca3bbc28080d506560c9c1968ed71db23b7c91f924d104658a47d148e59dc620947738eed0de63aec2498f06910703e477680650492199c3318ed71dde0cac92c48259d523bb437b900f1da6209476788e511063b8c5df8829110a32ec75b4bbfa01e3b4c00389031dbe3b740c7925291070c2427486670f9621fc91d924d27092096184906f1dda403c76981e3104a3b8c2748ff4904b23947748bbf201e3b4c0f1830900c23bb437b906f00ca3ec47758083199213b47779393104a3b7ccba888299930c240309188977f403c76981e3061201848378eed016e3ba40b98f950f9523ee283907891cb403c76986051dd1218e2749340903f0cbc77785071dca1434775808d00c623f4272823d048a3b5476c8307103e1f3493f947e903f0eac7aa481d9db61bdc837881d047a091476a93d51db120762818ee50a123bac2858eef20de001c14d83ab103a417a1d5c1f103e60eaa40ec05d011a0c342728fe12532530c018843323451f16822850900d201741248edb0b0a3b3ca5b8ebf0f6220743e280d4903b23f4194832306563b7c76c8eef03de022c83f480d8dee3bb23f1c7e31fbe0e0c76d906f000e3c0476f84211dba0e7c1d083951d9e3dac85d94fa8fc705c47af47e1a7b23baa3e2c7c5000e092476d8edd095205a4a5b839f02cd12a614f8ed50f6a209c3d6924f000e1f8476f87e31d9e0e7c46784a903ca3b4a3f1c7ad249e1f8476f829f1daa1ed4413922503de) (q (ReplayFast.packedGroup 6 0x3b7a0a7c11b0706053c76b80bb043e3b3c11b80d7104a391ca5b9206829f08dc4128e47029a3b9c7ce80ff0fc63b4a0a6c1171dc6209472384eb09da3bac777867f0f89045e10f8ecf046e209427484f709ea3b9c7ce8eef022e3baa08dc153043e3b3c1418819050611e43d6885f249e087c76781e91da2046c0a68ed7029e0e5476d83a9074a0eb41d58ee3067e3b54a3f8ed9048a106a19fc2371f3a03040038d3b067e641c77043ab846e3e7410f8ecf03e23bac4128e471a761f142be8678875308dc14184790f5a493c10f8ecf03d23b4408d814d1dae053c1ca8edb018a092492f8ed91f4a0c3e11a8fd68507046c0a68ed7029e0e5476d821f1d9e08dc06b88251c8e01749108031000a00e401b92271dc23b541c18476829f087c767823701ae03144128e470492022c04480b30006003476c8ed100e20f6c3d69225256a053a0a6c8251c8e09241878ed5046608dc06b80c502360ea43d6921905060e0c0a6924f07563b6c7eb8ed9050a087c767840124be562c0f48ed0829b0c3c76a823307521eb490c8283023608dc06b88251c8e01740a6848b11710ea61878ed5104a391c01b83a8861f087c4128e47296e0c3a245c08b0112003c76c8ed12bde0a0a187c3ab1db6046c10f8ecf046e03144128e470492100418781e903e2078c7688eeb1da63e7423c87ad0f6e4864442848b1dc63bc4777935d0706105c9668eb0891708dc10f8ecf03c63b4c7ce81f11dd607a476880c1104a391c0038d3b0afa122c770880d1ced122e02c8433005e160c8d04479846e035c4128ea6861f0c3c11b4401843e3b3c11b80d7104a391c045808901663b6476895ef240d0eae08d821f1d9e08dc06b88251c8e03ec76981e3240e0e0c1ca808b01123bd21cac21f1d9e08dc07d8ed303c60c3e06b88251c8e0174949411b843e3b3c11b80d7104a391c76f81ef061e3b6c07d8ed302e2046c825830f846e035c4128e4700ba087c7678edf03de0e5491e924d11721eb41878ed7070e3a0a187c30f043e3b3c76f81ef104a391c02e823701ae0e5445c87ad07563b842008031006e3b5423bc23d046e031406088251c8e001c14d865f005e3d042198ee5246a3b8a200c21f1d9e3b7c0f788251c8e017411b80d7072a22e43d68400875720947238039046e035c4128e47000e092431180711f3a17aa1cac2371dbe0e547698f9d104a391c00180d71dda1bdc03987b5104e4ae21cac8251c8e000c10f8ecf02e24f7a187cedf061e3b5c1d583951dc2001c0458ed9048a023477282370182646c76a800d0706087c76781ef01ae209472394b7074110064128e4707530ea411b43a1829e48149454395875600340018383043e3b3c0f7823701ae209472383951db603ec769817129f601c21cac3ab011a3b940458ed9001a0e0c10f8ecf03de08dc4128e47072a3e74769842124d50e561c1821f1d9e08dc06b80c71a761004912814f02d23b741ca83a108ee1ed43db8827110a3bb437b87cb0a3e0cf42fe84bd05b645fc93286ab31221cea23bc8250c46391a200c8251c8e1eb431143ab843e3b3c0f7823701ae2094723805d11721eb43fd84010756188c7704401843e3b3c0f78237104a391c7738f9d01fe3b4c76d842114490eae10f8ecf03de2094723823701ae03040038d3b1dba0e541d0833f1e763b5219fc23d1eed0c3e10f8ecf1dbe07bc11b80d7104a391cad4815382a6087e11b88251c8e087c07d8ed3061e05f4774430f88ee0cfc90c823701ae20947238d3b061e0e0c3ae83ab1dae4b342008ed906c211e418b8eef0d4e1cec7c985811dc511e61d58ed7067e48641878383259a3b6411b821f08021d7423b80fb1da6035c4128e4700ba4ef41418ed5001e0aa445c963f03c243ba23bc237043e03fc77384e909d63adc771440187563b5c19f9219061e0e0c9668ed9046e087ca688ed52c32485c76f43ff8c0617a21d5cf09061f087c47f8249000e059c19f88a5046e087c07d8ed301fe3b9c06b80c5104a391c1878ee30b0a3ba40d08eeb03ce5374154841924963b5476f83ff07fa4ef2187c33f10be08dc10f80fb1da603fc77380d7104a391c00384e9295e5f247778ee50d523b6418787c903ce39f43f0433f8f5a08dc10f80fb1da6035c4128fac843f0eac77185851dd63ba44128e471db60cfc76b87150ffe21fc10f8ee709d617fc751421f87563b8c2c28eeb1dd23b6c4128e47046e035c07e8ed302fa079c300821f1dba108476f839b26d90eae76d833f1dae0c241d587ad10be48647ae8285002e11e21d5c8251c8e08dc06b800704920eac94d8166875720947238edb067e3b5c11b80d70182001c69d83830eba0eac775857f0f3201cc9478ed5007220448d08f771dc10eae18488251c8e08dc27a83ab03ce3b4c7ce8f231d0600249e48814875708dc06b867a867f001c124833f1e12059a19fcedb046e03144128e47049234ec0af833f1dc616042c485851dd247ac775829b2952197c7778eed09f20c347d986f310d61b843c084191dbd0cfe0b4823701ae2094723931f02d23b6c11b80d7104a391c42f8edd053e5f2476a8ee5251612a432f847b09ee3bbc7ee90b0846f08dc83784771dc60cfc42b83ab0a12122c77543ab903e3b7c42b833f08ee3b8c03588251c8e09241d58ecf03e23bac9c9868087571004773833f08ee) (ReplayFast.packedGroup 6 0x3ec63a198889f5f1adcc5a4fad8b9e4a327d4c6c72df13e9e35686b30a16592252aca5505713e9602a91d89f47036c10d4fa183d266227cec5cf0c4a1dd426e4f338fbe493479993dc9f2f015401794ad04f611748e045eb80ce08fc0858055005e471410183d70bd64cea40ac2332aba205443494ae9f2b13dc23d4f9380ce07f48b94f9183fe528a7c6c17324d13e2e39896309efb07cc3c0950e9ed7050c09b96149ebf5f7c3274f5d8892165ccc945ad8c0e16b428784a10b693d56b4887669e970cbc28786fe9e771b0c9e6483b90760e3279cc6bf33453c9e39f95189e2b119c2bb4f138d9251c2785d4c10ec53c2636684149e0f1184b374f01b1960c0a37ec785237e1bf277cc4870eb2152c2c54ef58a020922779c32b05713bc6764916107bd3bbe8608f2705c24392776c7590b213bae1dc81669dd360dc25b8e8d01a93b9e2e581b72f153b960e9944a9dc718cc770c4612b293b7e31496a1325655a276ec6b30d5a3b6e19386ec91bb237437c44a98d9a12a22e9d9a70e2d15ce2e985729db303ec1174ed78b22042cc0f4ed58eaa5f62769c2d7049d3b462ec943e9d9f40547cd81711d350f4e84683d321293b26194829a9d8b18a440c4ebf8d76460275ec13d28a53aee1ab88e89d6f154ca234eb1807e1134cb380929d5f189c38c95150d5d3ab61ca87351ef5060602f805d030125562ce91da8f27018c3c9453fa61a456220bc32d040e3ab40ec935d082e06cc0ee875d0a7e006c033806b2b023abc4aa81469d5f0cb410384170a7e4d743ae806706c201a41e183b68a7f0cb41038ead03b2105c0db96271d5e4e0c3c6853f154a51d2757cead065a081c0ec8417036e589c9c98eaf0eea14ec3124eaf865a081c75681d9082e06dcb13935d0a1a07741ed81b306c218e4371953b0d663abc29a84e300ae3d0414c824f1d620f0c7504eb589d252e2759c1e304353ac63ae8361065a1434b0f937a9d5f1d74c489547097662dcaad96f09d5b172c2e896268e031c14380877e9d5705e48a04ea982f24d7a753c17731ad3a963c496769d4701ac85a4ea186f252b274fc0f52a6522462d088911126217c3ff8475017602c410d412f89ea180423a812f0b41104620897ae9d1f05e48a0920126bd1f4e08387d29d173c8c274958e9cfb076402781d69cef015402881da9ccb4fdcbe44e5582225b3a727c5f30c3a13f42c643c18782477a725c78d28e901e63ac829723ca617c0af98610e721cb439b858f0b22485c284820709120354c36831f00f220441584e498bba53d42d74e478d660c0469dc5072aa933262f88a5e977f1aecacf4a4b805a0b641939608944b19041ca49fb8d2a10523c9d9d909ee1e4a47fc7892c7923f635e82d10601239628a86f88e4322f441687210c91220e360878d22f11e660a0879890e31b0c13496c290cf63b4ba786352a4a5ce20adc15b06c25a7242bc6e312c92096373938a903f61cc1bf48198892191a318c6312f351a0e0a0837e8c7718ec244868290230154025819c901b0d2c3f1c6c3266d1f8638d85688f8b099c86e479984e6518a38ac22d0c391b86c9a993e8db71414a6946818a5e464a33dc449226919e610081be8cb70d84c6345eb8c7e5ec22f4c087060e0b848f844a98d1e18a4c9b44a59d6a393a245c45f331511e6363865a88ef1cbc39891b888371b2cabb44018faa04b21d5c10926b10ea600e81352f150e9635e82d10d650e761ce8418872b12c49d2433f8d92545a187c6c704d656ba141c4eb03e622e2124c32d291d09160329862846f292c74783fd0806295a10fc4eb01be13042d581a70ff21fd443887bf094a002404941ab8eee07720aac1ff3189054e19093ce829f03a49db414d8dda141c359411b8146630208bc4d51015001e0a78ed7208a001c1c1814f1dae209472381171db60c34183811b1dde3b647719161204e19f4ab38ee4800f053c76b821f1d9e2094723814d1da605c408b823701ae001c12481551db60c1c1858ed91dbe091494781530f5a4ca47684155829e3b5c08b821f1d9e08dc0aa8ed91cca421a0aac1551dbe053c76b821f1d9e2094723814d1da605c411b80d7000e092412281531da242bc98b4155846e03fc773814f1dae087c76788251c8e05347698171022e02f405c80d7215e01c43d690b32b45054e1ed9427037e172c104414f9dba045c18a8edf062e3bbc11b80c11efa3b9c10f8ecf104a391c0a68ed302e202f405c80d7029e3b5401b928b0f661edc400888502a64d74775860319764094aac4153822e087c76788251c8e05347698171046e035c0a78ed525161eb491280b902a9053e08b830905523b6a0a6c117046e03ec76d830b1dbe0c1c76c830d1dde0c2476b80bd029a3edc3d6414d846e03ec76d811706123b5c7a58fa48237045c1858edf060e3b641868eef06123b5c7809176822f087c11b80d7104a391c08d814f022e3e7427584ed029a3bac7778ed70db627ea08bc11b104a054c11b81011da6045c77181ab1f4a087c76788251c8e05c40a98edb029e08dc06b80c504924a2c3d687b5249e209c1418ed92c520c3c76f42838f6a209c0a98edb029e046c08b8ee3046e45dc7778eed0de6240c9b68ede82a7053c08d80bb043e3b3c11b80d7018a2094723824901fe03ec85e8ee71da63bbc275814d02e23bac76b935d2b52)))) (q (q (ReplayFast.packedGroup 6 0x246c252819f078e2662487d2051f4122d61e3819e8d17165ca809686894b0f340cf4217842e019403382290332129448d4217842e246c0338065033212961f7813d1289085e49d819f00d6019c10581931f8e56b4af585d912ea55fc4c089ab0e92573c4be419f894a085cca48927033e247445a85cd12ba1a2cb59844713f2248245ac4a5033e085c48e95eb028a42d210bd9011236067c929813d129d067e48d9949033e3eec4b084a5124e04f4c4a8996833f129448d806900ce067c10b83f7076224541fe8928842f01ac0338fc72b5a176449495cf2b7624049398920833f067c937893a833f3eec2528217116a082c0cf806700d253bc7c58fb1122522d62cb85fd0192030445a822f206d085e10b890f116b165c03580670b1a494c2ec811f1169243e10b85970bfa246c25280c9018201ac034806700ca243c11789151f0640d480a8e7f0e9645a41c389ab11f213d40f888512b7e109210bc59712363eec252820b042e083c0cf8913122a45a447788ed111245ac41b8eb9023e62541f489169d73129448a891b0196032403580650ad21c8c49484192cb25b042ef83fd236e3ae418b87c92205067e0338065033d49e60f3821aa4e71a4c4dc8924a4df019c0328229033d3eee1f7891a9307260c7dd494f87de253a252c06700ca1294060816900d601947e3907709393c2e0a285770e720df24dec6950e963c2a4dcc06b00ca165c24e8539127526d631497969237246c4de49b188ca40924b6cbbf0e6a511a48dc91b136a01ac0338fc72b5a17644d8896c936b246c03580671f8e56b42ec89b1290a26e24d8d5cf2d6a26c24d0c6290d1e191a48dc9b524d626d449d97dd13725624287874712362684936c59724d9246e3a3891b24db63f48de491b8b3a246a935c5392b1149a639c921505ae0f9292cc0572f454956168944107c61cdc1b08207260250721eec73b07ba6602929c06500ce0672928c6ad0d660c9ccc0524b8a524a9a362c4610d89492623291c70eea1ddca3e40238056008cb63936121b9236626088d8a48f1de43b9870ca48b1bc437b90fe9cf31dcc3bd861a802366ac0088e788b6f16dc28298908cb7196c91ac3df037d419e8338150a4671d742c895ad0e72488a2bdc5cd0af548a68b28578a44f100c60a5223af626382910c565025d11462b2804308a1487e39d92158ab6485290dd2fb0aaa5ac290bc2290ba2075a90ac559005d482e6018c9907f231428d9c03b2365481e3648680a407078c8a0504f89da1bd4290501ba0b2413c336901aa40318940fd861aa1bf18cc86f8edc8fc322243f0422d874a141ca0e4101865e663203fc07f045a04028fdc6bd0c820b3c35749f582ea27d28fac6f11536231455351e5a2c21aba8efc2d1108946fe0f783872c360f9a8dcc089263146d6071958727e145b606c9654a1f345a48b696c09eb7019402499949eb304c40ea4ead809a11c259ac5530b1d2cb60038f5905c23d6a593cb2716622cd49218b2c9d3f12dc8da46a181ea07e403281a30b963a7c75691b9237e12e406a824906521a84ab585bf305e1cd439c86af0d7a1e84bc5802f0322657c9b0824e8d43068c74f806501ea172c8dc91bf21f21cdc394872f0d42172c0fc91df032e4bcccae4fe189da3f828efc5cb03f2019407a80d506524bcc82e83b72fea104a87cc1a300ca03d474f85cb237209240fc8ead0d5e1af43d0978b0322477ccae4d13a2ba1bcc87c4d119a22344c3478d0a99ff338c2cc8cfea3bf068cc5851d988265dc4a3c51cb965a2cc43478b26a37f172c0fc85c30e6a1ad41969396a37312dc2e085c327261cd435a4e9f8b9603d40328e9f096e46d42e085c327261cd45df86ad0d7a1e84bc58191307d46d62e285ef0b8146ce083937ca23700d4070817700e141d604583072479205689790752236205484f519785a255da2b6c4490ada20628c5c5072aa54626167864131b145e6167824ea2b30b3c320824ea26b1d342ee8786a23b145437f510f82be0f0ca2d50fb88c2409287ac5972a1143be2148e8aa1d761c401786412a7543a628384baa1cf17d472f4f3f9cae05d479f4e5182e63942872c7370e6a058c08e50df8dd64fb286cc6372e0539aec388e6aa1a702242d584f12ec5434612d8269005d423e11a8233211d39ae3ae921b1cd525762a5895c966f0ff41fd8b36a18f627c5af50c381c257827a4cf4932063e2285ed10721b21bd48874cfd99fa166467050bb87d2311285cc2a707750c4618a8311211942de1a192dca16b256cac150b38e661642571cc8d07de2e82568cad115c542c64ad957ca15f100c8ea4fa383c23e8a77ac0fd1de93b7e3478ede9d4f07847535087807210421f3c31507cd39ee0f18e7aa0f703a4b0e49e58e822792339c7490ce541e60459718a0ef07ec9d950738d6e5c12837c1eb2955407625f901c9e0f1b2478347158a761c5274fc0651d3d18ee3ac863a93e30b6c4f8506d81fe054a835c3c7289d090e1219970a0c766ccca5505f8066663a82ec18b32c5412e18f920aa08b1d64bf7502f89f651ca813c16f3215409635c93a2a0231adc85b500f810e65ca804c1fd23e93fd63ae96069fdf1414c544fdfa3c2614a7eec6b730ed3f6e28695da9fb313b4bf14fd788765d1a7a9c06d1ea53f4e07193fa9f6f05f49254fb3803a4caa743c16f1d0d) (q (ReplayFast.packedGroup 6 0x3bd600d8ef49f23006c7c845d38036174a7cbc01b1f2d413600d92e6903f006c40f46db80361b6a72ac01b1ca940de00d9614a06b006cbc94079803601e2412c01b1049046e00d811aa037006c9164f7780363dda80cc01b3235055e00d81568493006c1244feb803645f27e4c01b30d9332e00d8cca8c6b006c31a4fc780365a5a0b0c01b02c13f1600d91c09f87006c7f54fbb803642b27cfc01b2efd3e2e00d945697db006c5f64f83803663aa7a9c01b322104ce00d81329e83006cc7448678036219a766c01b31813b1e00d98bc9d73006cb5f4ea580363d0274ec01b314539fe00d98629cc3006cc394535803614d250ec01b30cd286600d98709427006c95b4a0f80365fca505c01b2ee1281e00d913c940b006cb7b4a03803654924ffc01b2a6527e600d92c493cf006ca6a49e38036528a4ecc01b29ad275600d922a93a3006c7e149c7803650924dcc01b27e9266600d9360932f006c9c9498180364e524bec01b260925d600d919c84cb006c13240d5803603524b4c01b22e500be00d802e92c3006c8b2495f8ba2392a4adc8e12839255e3a19474924f1a54493494f8e3e2062461c4491eba1c6438d88c30c8d2516b9d966a9283166c493493b8942404249ac0a727c6076c250976092571b24053830092531b0c7524927ae765a9229fc69f0efd14de00d8f7b037612c435b91c30a6e492c41282d50d61026600d8f7b037a511c25886b707b614fc35893930a6e0264aee492585a25d441d249218d560f9248fd89d01e20d421cac39507b63dea48ec50d23ed0e5635d84b1072a1ac431c93829237094408f9462922f006c90a9929005d245639d88e180364c3245ac01b301d1f8e2e4932c8f83006c12e97f30c7e487a38ec09b23bd14a6c6681dc88b7116c2b943a181c60e82160c03d05c608d404887c105810d3600d814130e9085e00d80a71e260d141a685d7281e076cb39852909560cfa0cfc78d2e1d033601c90ee81971ce48594027804e0dfa064c14528461ce42bb40c18d7a1aba035c5c728d101a690c87ad27dd019e274847480cb169c25d40278e7215e2012c2672845006ec828025004e01ac0328a0b09361274223850f1426085c00d8a0f0182476c29788ef138e21d4444819f13fe11944e895f5098e278c25093da8037009c0128a0b00d6019424d849d0a1e085c50980cb019a1bb400d89211236032403480672aea10644be83fd228a429c7e091371d861b540b88f5322da410c0e68f28842f006c490821713a2166c2cc8a0f290a24ea10bca13088e11944ff819f1d9a283a0cfc06900ca1d1ca62869504a255bca5f40c1941e0194035849d0936282c00d89211236033406480c1127608bc2a082150b3a118482a894513fd0096013819f0e3a085c0128a12842f49ac49d802700d6019424e850f004a246c00d8921141e167410a95ed12a9009e10b8027033e1c7693588b4804f085c48e819f1236009c1e487e2804f009c10b80cb0cbe0334376819f11c20f2438e48e180360324060806b00d23f2480d471d92361a3c4af4027842e032c32f80cd0dda01ac034806700ca55d44708027123e1c740be8e710cce3982470c0cb0192106432f80cd0dda006c48d89251252245434786cd07fa451a013c17302e2009a10bc91d042e2814bd9806500d61274287849b088e18a432f806911c20ad41338927143249ac85a8916924f12a450e48e1865e0d2c50c894511c21bfa48ec217123601ac033891d2b5a59b44a0491f80d601a40338f9f1f8a199c7e7491d923a0194035849d0936118406080cd290a150248ec06b00ca126c2328217033e49ac45a89178192006c060822f1276246c0358069124e276410a8599129d22d63b583c912b5085e3a488b5042e245c349876311ea1e940358065093a143c48e9765140d247645a8749042e245c035806512361d24349876311ea1e9424e850f22c6032c0608069306a0d4415a826f1255085e10b88b50e92006c0358065126a247c24e926b08ca143c49d926d123924d600d891b01920304035926b127608bc2ce8215126a56124a7d019126b41343339054922f006c06680c100d601944928a0309361274223846508c227542a0859b0eca23bc44495f513ce17b47e348b580d60194c05849a894b0514bb9421780d6019424d402780d201947638e9c8037067c1e1801a804b01ac03495f28037009c0cf891b078e253c00d806b094a067c032849b042e09441e383cd004e25842238025116a5082012c91b1332246c3a58025126a53143f1c3ef12ad009650594c513fd006e00d819f078e1294012802712c209ec15487e3122d25860cf83c72ae201ac0329520928b1a543478a0e926b54fc50148b58e6a1cc403580690d11129645a89350696129245ac027019a0304035806700ca22d4ab8813f2fa206641148541093924d648d802707e224d4a108739284624ae1f7892a894b01a403282b4804f085c0cf891b00d6019401384a5078e25141058229093a24ec28789990e9626e48dd4945833e0f1c01384a5042e246cb83893b00d6019c03281990936047c223868b1331245e4ad806b00ce55f42c64913888e126a427c84f0849009e48982170e96157406680cb00d6019c032858d2b5a245c2f6849d0936573c29791830dda50ec01349178bb2019c032893b216226ac09e89689227) (ReplayFast.packedGroup 6 0x2f8a960c6e10d2214da95fccd90b362a7a95dcc6d0b3629c229bcad30a6d4ae62ea91cf25494ade1f68c0ea56b0514785837d08ce115c73052a58eb2121c2a58ed7289917c62f8904ca53f4a94136825d253d4ab601592ab8aaa607a75ec3c71d794a9e39c835f303d4a961bd83810282398294fc34d1cc20df2932c48306992bd6c41989715e92b0e10382030b192ab655683f107d22b0a556cbb307da2b124f8c7db13e22ab4557522ba4562b9a7bec4f91ef948ae1f68c0aa4530fb4604521f8eb2121cad68688a3bb1c7c32651658e8e1e1256fd16507d20fc456f516595e20fb460a4cc7b05e331a856d5f5171d3ce65eb83ef1695056e8ee83f102b53c7e063835089bf0c84159409f813e137a735ceb903b9333615d83990569332e1a78f38804725540114a93952633342ce8a8892ab1d7439f86330d7258dc81289552cda5d3c66390191eee10dc1b09250998f09c412f802e905b1d944778889105a5ab41b84659a95a632432c4c438aae058c2c84ae382226322363c6c7215926ae06280d30a81266604283c30575255639f863330c924465aa83fb16cd1f168118eff05c240c23e0ca030c6a19522e9c6e52aa50ef677a819880472b8c01185d1076f14e43c694510c361adc2e94297a456487a149c3ef2e7d0a3e57783ed182508ee1f48c4280470a4c4888022837b0d2cb00415b87da3042011c0230526056c64083ef04762e520adc02302b606f45698296837b0a4c01181bd051e0fbc11d8ba4851f06f40ad8293051e1d2401183ef047629045c08215135617642ee9431171508ee1b08743077a469cc4a826d04ba266431f90d8837b056c14983610eba0a3c3a4802315c63244635823b16d21d0c1de91a704da0974a0390d918ee1f041b0875d005606f40b18ccb1cd60f941db840f252a1a9cb88423b94de5b2c3b28c7711da4a7c11d415b8526056c5714537951e0a5e2cb8a848527008c14983ef07d22d5c3e283f115b50a4e60883eb16d21f14914428f80460a5cbac8b9f0f8a2c8a011c2970d22008c64b83ef17561f14bda40238d220a5c0118c8307de2e5c3e283f11635008e149828f0d220a5c29b802312235d4c2a585d5289a49a409b88e080471b841b08911042a255447b88b728920fbc78f8cc7170649942a98141004623847d84f1f8e8e26ac2ec83f128622e343e28b1292230fbc52187c5122114de34882970a6e31b414b869115c61d7478f916516d53c7e348854b0e820fcc78f85d515de1dd42ba93bf24d20d2c09b84571cfe3e94a7b82fc8a6f0a5c348828f14e20a4c1b08691052e2b8c9528b6b0e860ef48d3989504a209b412e811f280e395486c8c790c4e14dcb4396b70c9914de22384490a6e317a952c7470d225b2c4aa8c7911da5fe494fd43122d60fdca01429385261a4414b83ef2dda1f14616c3e907e22b72488c3f114550a4e348829718260fac5b587c507da2bba147cae3253e056e1b083c3010a0a4c3ae815f239e30b4c30891102b60a3c94a91cd286a120402b84711caa0264be052a386960b44a9352a1992e0fa4627529fa53e0fbc94f8691052e0efcb76529f8d220a5c60983bf07d62daa746c5531d19093612686b0a537014c0ee529783320e6c0d052958a5a14f406a529387d22d42946c40d081e035256cc3f115b14a1e3a385dd23794a163be87770e1d4a0e2fa85f91fb54a062e889c728a10a5e571875b052e64ba939c20701a92b8e9118ae30d2a1a4464986950d220fbcc0e87c516570fc4595526f88ae00ba03cc3c300f149b61f78a72a4d7143419080d4a4d3119ca165253adbe2e1286ed0dd240b0fbc1f48b5aa1bb30541f58b6c97ff12148e64ae397fe488c9028d0130522a6c86e8cd5280a2b8a86ec7490eba49a45d083592d8e04d486e811f0282494a934c3eb2d96339cc038c44a1df058c87752058d26488c68292230d262ffcc148a9919164814672874724d6334ca029268a4d75b2c8f48b9f023e5b1a902d807240949a61f78b9ea4975b345c0523987de29ba919c1431cfd2ffe5ff8c8117fe33c43498cef24720fbc5ca4bff97fe48cc1df8a9b2d8e051466a924b1919494e3a4874323d21f04673524b9a1208543a383e9135631142ec85dd2862339a91cd6c721ba0a5c8228998a4672ffc5d097d717ff2ffc916c3590e865b1c01190dd028226643ae8555122948ae1f783e916ad44f609b913ca43f487c608522987da2bb25ffc69324462ffa7b5c5d51ed6486a911c63924353dae7b5944ca43f0fac5b4521b852e5e3a90acc8b240b0fa4b1051f79caa5d3281ac555206947660b59238a38317b459a51bb89721ab28cec0a70bae076249ac5d7126945f62e8822903ae40240cd51238dd21bac06a51138dd2555c28193ec9d873f047618171208544464dc85d29e3f1d042ea94748af30da4c0f40278af2009c2a8854f04e609840174f1da2263c7c26084bf1e393c7e88884c51e3d444e79091230986444a294c52903b545ce0a298949e973d2c959516d9e8e65828b2c1452d8d458e1908ef2a28f07fcbba401b803649a289ec01b245144de00d964aa207006cb3950ef803648ca875c01b2429436600d9222a1a3006c90d50b7803643aa7d2c01b1f4942d600d90d0a167006c85b4e6b803639aa858c01b23b13e9e00d8fa6a15b006c86c4f6b80363daa774c01b1dd1))) (q (q (ReplayFast.packedGroup 6 0x490cc4142a1854250944e442a1affa0844150867700fa3c7c1c0825d04de3ecc2384f1f8542084478f825d253e3ece31f8fdc9e3f0dec785c7390e6e255e222929e8cef0a84108849d20da0ae4195901114a90a86bfe82110cee01f48998957088e124c1c0825104de0a849838471086e29d4749981f208a3c2a53ac413208a29d489c913b22864bdc7944a75a00629d21c0c38106f604d439c8733303d295e190835092af295c24a467784221d0c24d849d12ae496c280906d13561504a0882bb299e03f433b867d0d664a7c98d877d06ee0772785c7451dca33f45548cdd2486056a772d1150dc129d65688e970c9e45ecc094a578a0250824abd1630dda3c7c52a421184224a7c21a97e4842308444e487332fb608443548a2f2a46099c354878f0d7a3b9418042118e861a9494f94252a920df41bd826f086a4ce43ac8a75092a1c0c836929f04de10d4785802d0d52104c373829b14aa255c10881c9039e3ecc5868ad715b20fb41f8859914ad29d628386ed019e12e453a92570b194ce621a9338a84b1ccc95354218a82020c24d483b8e9e1e1441d8906a8274d7489b83dea8231a1c83682b8a6731d54c064c9581fe0d42626cc4d07d2325223fc43b08fe3b72670d9b119c14b4634a88c2a07312042c54aa3954e2a8c81c8a9c945b28ac5168a29248628c2688d2d11a21464e29786bb2325445696093390a6d441e3478aa6a0072b448838e969f6761444c19115200529d67d9816694c729d41f48a62a80b0d6c7308a4b280929ae53585dd14d93f7635b8fdd0d59502606780c306a1501e7a3933d07c140a681490490dea4102a02c73727e63982726c4831c994b4696886930d2a3412a01d1230d0d4ffe16c93c0a7ef42a446253f5a05e12629f9c4af27494fb62cd8a96a7d318fc35a4cff81060ae267cc2790b26125266ecaa319ba166467c4aa999fe2aa267eccfd154d4b3e25b93e4a1ab112467050a98d2a1a4c54c8cd323d23392801d0a921aa3f3c80192cf22854f9ebbe8762887b10f42c8468d8eb240dc34653df821227d20b6cf7102da3b2a7a4c05b103d3d0e7a4817702e23d0a9eac63927954f3e35b8716a7975a5481a802ea793554c76e49e58c7227929e3d9031ce14f1684f81751f353c86815929901b23c82890d3c50cca199c89053c5a132198c85253c1829a1aba8d1d3b7230e053431f91a2a76f238435753b3a0aa3b2c0b88fcea75f0bcc1f2520d81b648329d5d05b1e0a0b8c84653a3806a00cc0034d139a26457c87e86f522b515b634786290ad94e763a983c90ed947063ae815f238118d631a8a192a753f26b908762977b520481b8fc894d329a42ce859b18d111f6275847c9777112459d4bb7976e2eec5de88c317694e6645e88890c8e1c7c2b5494f929e645295bc8bd28da4adc3244935aa1257d408f8934a56f111c95b45738a9615ca575cad70b2e2b6657583e915b14e561ad97f4a7270fac604538f93aa665c06a53419d9a4d0401752b784a23d2a575d2b715d54e2e60683ed15d14e162e696b2a7030fc41f78a1e94d329a42cb8a6ca6fb28ec2cb8a3ea6c30fbc5bf535995e62d8a9aaca910a2a29ea9a9cc6f128a31829a3c143026e18d29a0c1b3228e42c2995d2b31d4a0cfa7a5cf4b1e252b169958ac5167148a68b3950916292b5691483e907e22b52488c91117394cd639992a709023982995c3ef2ef54ca604d80d4a64f4a5438b4a5987d229628ecc0e923b14c9651b83f314414c7622384a4a607036498148c38b2e230a827c0eb209d4c6606c935487ff13ac1ff52ef81d24bba976c0e925d93ad60708eb495c715bc57153178b96517a8c7c31f231d05860638160a0ef03f483b4e479c8e1aba989c4e733a14c3602e94909feb00ac7fa53058066579a2f4c0dd0bd140b627b902c848b0134122447d81ca11f27f0c30d1fc14c0e01f93ae914f07b445352f3806a4c92774c5531dd14bc601b93de8fa705ec3e94e8386123a0a7c7c0e71f1d053e0f3814e87ff079c1ff4b7981ce2de2977c4e9271d4bb60f3976ca5d303f4c894fd78eaa3f5a562c3f3158948ae1e7912c95af48ac1f88ad6a5cf06cc50752e5949a5d2296ed31b25b7015c23852d3938e075a955c759090e152cc0f5229a4522b92937d82d30960ff41f48bb682db05b47e7524584da015c1c04489805612249554d13a48a344a149c2932eaa5cfa936d7ad18d943464fc83de988b312c3488c44926b111c49a4c9387d2324a09cd759112d032612e8e7e804b0094064813906ba119c9374ea38b9a4a9245ad0d124da165ccd84133878e0214a1a91cd30423a8c099802911692ffe2928bfea5a334243488d0ea5930bdca0852c788e6125254dcc8d0d22324a462c8c5153518c6138863094a3154c2f69714949f29442cb859d149d49b6678869119ed2ff60118bf70d222ff2868c759090e5f9431e845508c600bc0ac90d0943b49b452240278baa0514013846708ae099c50e52c58612653a961c1ff2601442e322995a9f8b39fc22b8fc4a20f1a445655105890e3f0a78dd62d282606bc16a80d4843f441c882910b1fe2087c78d4f39adda2daa4d9c3eb136530b63a5874917e92f8e399858a96331d2c79c4871814221c22e0c49d093e120c23841bb83762c642e08739314d2c660dd85c295972b2c58c428f985a0a3a528ca510b36) (ReplayFast.packedGroup 6 0x4974936844918be0fc457e476d86b61db23b0d46304da09741ad8a0f1d9a06cc9b6947901520552370c1452efa1ad41ad813307920f1c3a1811f06f2050409a88e1051a0d3446286e12efa272446287611496274c5f949c9953e33a48f48cd88ec35df4462876311de22243c78ebf0ec227244e9c76311de22f451586292f4a47a440c8cac93932a0454688c3152d231685488c519c247a4675869119cd1b86bbe85c10dc2292c3b188ed22d623d43d288cb11de22f44e489d314564974314898322ce47a440c8caa94571d8c477926d273247a42248ca893a71d8c476916b11ea1e9446589d324ba54fc4c18a7c93a728ac1f88a7093931d8c3b6cb072e2e5fdc2ec84b48dc35df43b188ed22d623d43d288cb11de22243c78ebf0ec21db437089c9130649724e4ca9326a60fc491449838c525ad436695692eca59d40f996a90ce2018c18a82e7083a24c4c8e46e18ec623bc370926d23d25cec654476d8eda54fc53e88ed22d623d43d296b50d9a59d4535841d2d511db65488a87118629ea3b0c53714a91ad61ad826705a258041a192e4851b3b4c16b828d25c91a1ea65868f299117067a3947904060f82222c057009e464a21ecc5507d232721b9c37302fa05cc73443739d0205d47c241458e86051412e813306e629d2169c76d15c1051609983c7028a0b4c1bf43818bae3afc9a0837794961e3a169c733090e4a9a127c0ff06ed05160a2813306ea0de4343874302824f520a2c2d302660dd41bc8639088a093c1538145092257320a2c135028205143a197eb206a11c2127c135028205143a185c1049e0a44932849b08e210f498d424f856a0e0407f8483049e0d32222c14102660dd41bc86390e8611148fb42d3826a050409983c90e86175c996878f14960d341489104849f18e4148824f05a65f4a222c63908891a1e31c829122f119f61fe8d0a888b0a44769438187020ad221ec639052245fc33e8ea50d690e06836868686fb3d0c9e38e5a86f71db455d4377b13a0d42108c21108060ff46044211976a0fec5e341338e8604cc2e88e4b042109be66e852884230ddc8d3826f22e604cc108835b04ba3bc4c4a89d3280e605c08f89c9253e1d0cbfa8555090210f42c68e4f0e8a629ca3c81c7314e51e40d185d90ee209441bd80830556504c06a82d507be4fa41fb84a106fa2a8c51693f7217d0df61be8d1122423f7c482889d07021a34a0097a8870342948608eef11ad0df6896903b02e63efa1bdcc9505aa0f7c18f82b8843f3de47dc8ff10212087a1bbc1330ee24a7c1bb837d028a04d408f837b04da09bc12e825113a627242098211026617443a185550c7e1cec3a2844514961d84884910d0ec20e0485488c52152166ccd847619d2e400c93782370b361d82222c5ed122d0dde94f80210e661ce409985d1088a0ddcc2e898286ef0ddc133835f0a525014bc58cdd8152030c0df4c9592d21272628c0832245292e22a86bb095e14bc2da476d87da0fc460b47618ec21db447742118e8608441ad8a4a84231d0c108837b04ba29d613693d484231d640998739088a08444c1d29f00424cd2222d3db0bda4a7c21d858a842304f48be413382660d6c94f89d3312a501c31f8211088a1adc356863b1fde10ec2c6463b836e172c2ac84b90b851116099989506b6274ca03929f272a11145939625096b12042c644458e8604cc1ad929f139218fc2aa873b0e8a29d43c79173234e09bc1089609272a097431d8ef1312a274ca03825107c20f7c0e481af038e070416a877f0d46260c5868481096a3b9422282ab0926337467e8aa90d9a3c6417590932201260e4c184810b1a46bc2fd835109fe344cc288bd28d1b1a34670869525bd2fce51883f114ed2c9e06996f494eb1554b964a55960e5424b8b453f98de31c48b88c6c84236524099835b253e084437186b70dce14fc41281af07ca1aa452a85d726112956099835b1392469c10886e30dce14fc41281af07ca1aa43728f1b03f24a7c13680a903b21ddc52a843315852956373863f14ea1c1c52a8491317d29d6b5393ce8a7f020c1a78a54842304ccc4a835b0e861e3c29f821106b61d0c525d29f0c7e469c136825d279514fe1f083df039214fa108d343065a5bd2099d29f042204cca8e8021005600b4b0486b70c7e1ab49db84b914962724133834b0596393414d82b2949702a416c989b019e4a1452541338422582424081328d1b334c66c86cd19a912d624e89ab192a2952099c2110c7e12d4356877523220084108802b0c7e12d435686bd27d245fc01682d9019e1df406280a914961a342ac8445088e26acc4d943b08264ad4159813304a2607c53a87451d263b9485e8cfc949706fc29498a103b112d621a84b5284212524abcc9907d231423b6c88915a249bcb9d950918b230741fd8cac8543604c477815b15ae5cec56a4211a53e120415082110eda4f8c94f863f14964fca3b7c78f26591db622a929e85430a8497182a1328e084495a876d248a11c4016843708721dbc133895723221dd475e495784ce1d0c9ce87530eea49423b7c2a106f61ccc3b743f9988232241fc8bf28edb3c2c1bd837d04ba09b409a88e112ae1cc43b6877513922c9c3448ebd9dba034c9ff4b27a2fe1aca33bc0c5018e1bb2150c2a120d6021475e91cd044241b47798f8287032c9c56f815b051e)) (q (ReplayFast.packedGroup 6 0xd2c51782cb0516052c74b823715a20a842ce818111de23dc45b8211083e0fa4306850f1e26026c1098c27004a1c4493786e320065cea109c3fd28923ba45dc421182660f1c013814107920974133834b0516052c74b8ad1054208dc2ce818111de21d404782111e2631941bb953f099624ec565421182660f1c013814107920974133834b051628bc0a58e97054208dc2ce82cb06d61d1c10884030136084c3d597292379084e774988684233a5c15082370b3a060447b88b704da0b6c5d98989130a10142038f130f360fd410880bf042608e2136d9570bbe1eaa11cc60d0c12145c14141818eca08ecbbe414b82660f240a08181029630fc1f48c8682970604013825d0696099c145808f145e0af4165813302820f1c0a583e91876310414691db1e2623bc60f8875047254fc265893b187908e62238449094a30aa0a5c28b011e32046448c0f179a26b44d48a6d1e26026c62d8ee918ea09b41ab8747120245bc8ed950311de23b40a5883f10ea20dc1ea838d0b5216ac18b8ebb0472132c314862b050a112c3ce428d828204cc1e38a5d0b365ff46154181804e09741a58267051628bc1658133079205041e3818114c60a341f48215178631543a7809b067627cc2cc97fd18650cee2ee8ee918710a36531828b17aa327460b835701363ba463e98430f460a342cc97fd18e10a365ea98e5120a22243a789f302d654240128c70830304cc0a083c7030216742cb97fd14b20a320c0c133078e050412e80270696099c14580a7145e0b2c19d83e9030229946138c49178a08548b488ef11ee22dc306850f004a1c44c2386e32e761a44627418187d20b6c480916f23b617842ee88f711f21fac45b885101360dfc10a81810c1a10947ec8ee9131d0dfe7748a5a86770974013834b04ce0a2c053808f067632446328bd722d223bc43a83772a7e132c49d8c9686ef111c22484a518e50cee013825d0696099c1458a2f0596240419d8377310d0cee09983c702820974013834b145e0b2c133828b12020dfc8ed88ed106e23bc41f85dd0bc2177c3a3916f057a0b6c20986ef01360e141ab950307aa0e340a58317034e1fdc41388ab06761b7433290ec870b3ba4606437f94d60dde04d8ee8851b04cc1e3826daffa29a212ec1330792050401383c704ba09b474b82370542167411d828c85430fe47c08e9084db04cc1e4814106f60504136825d02822bd48b786cb028a0a360a0815b051e1a44a9f931d0541097609983c902820dec0a08133078e0f2412e828d2ffa3a4a146c14104ba288c56880270d6e175c146977d15961d9492e953f11de09442238889094a49bc29885b52386138c25780a31cc20dfc08f950907e24e2a146c23b004d09760a0825d04db5ff4575425d84ba009c0a0841304765df43b288ed11f245ac4288531155a0a3c57a8ad90d2254fc480916f31ca44fc22386cb0c06470c388938b065e109212ec14102b508ee37181458c725bf20a0c6b50e86009c35b9455272a04cc1e3835b0b8205140a0863f09021634c538fef24ae1ab20a0c1410ec105161ad8027028a1b9c97282d70d52009c35b85310bae16d4231845502824d020a2c743004e1adca2a835b02660f1cb0485d70282518c973977681931b04298845f3265009eca28133079203240a2823b004e0dea11dc145004e09720a2c0c9028a04cc1e4828d04ce08ec626843d1d2e255cb3a8905121222f43d2826d07d222f46238c330c521a3cac88819088e3d2c612426d98e2323c314868f2b2220642238f4b18c508ee146826702660f240648145078e5df411d8d11254209b462983e9193509b63b188f50f4a23bc13683e914ca30d4624859b2a7e25142238f4b184d09b645e8c9118e629dc314859b10324adc632423b828a5df41468267019204cc1e483c706d608ec1e3826d06ee0e1434890ba870b14fc3b188ef217622f41c2453f87f60ff45e0438587d2105436591fb0c52099c618881918465824ac88f13014e0d3422382af1e910dde54d8bd3182a29cc6378c8d0ec6543420183570b3618a447686cb2b761c949a985d90a8a25b463d426d9926312a11dd77d05b608ec34999250d9a23d420a88cb0f4a08dc568926f2d52166c92e86292a7e0c2ca9e80450ce203ac20e823331b508ee11d8695242908ee565977d0ec623bc47a87a504da08ec1f48c2f14c2166c4a28f5506ee3082136d2bb191631b4136946d06ef111c7a5428d82660f24064837b04bb03240a2825d15e909b695d853f128a317a12ec26d2efa1d8c47788f511da22f446587a522d62b7c0ad828f1306596a064c35b04ba1294a11845708ce032212ec6b5272a04cc1e4825d297a1ad49ca825d02660f240a297e90d0e0dda0a0c35b02660de40a08135069a2384146437782660f2435a939504ba5fa40a294bb06ee518c12894cb0e9a284445d8b1722d61514500838507e22b3cae18b30870b2f5464c9243070a28321bbc13307921ad49ca825d2fd20d6c0a28743023e0de40a0813511c20a341a68377162e1514a65862916020e0622496b910310dde1bb8ebe84bb051435a86e128c6094412e8b2924ba533212ec6b5028a0974136c26d0d2a1a445958a9a84db2c8c3498b251535097635a86e10e8604cc1e4946304ba09b41c08761028a5df41e3835b0b821d8c47788bd28c609441ad876d1ebe) (ReplayFast.packedGroup 6 0x28443669243141a22ec45e831522d6237cb5086f90df61784c8e436586ca638a583c42f1d152b8656f8fc4953f0d8c54f45b5895616d256fc1431e29028e23180a32a6101ae0a1806a82c7058c85b4acb975a1a3c5d44abb99320fbc5d64a578cee295a54fc25b23112a5e35d94470962050253ec05504f5292e4bc9734916b4edc3598507049120f699587032c111db616789168beb04c473545f381421db2052c0a508c6481a257c72d28a911ae39c90d880b70284134807d08ce050c02d445f8ba2605216bc01d036a04c4bc5419f85ae14c40cf82d70696549c19f86a90e21067e16b8531033d093607d910284331aec25784550b69067e16b82190d76067c37386e5250108669c88219004a0b5c348823b0525086610c8025152e1d7c012922b043308640128b1684330b5c10c822704421aec34098dd1d7220942559609049908660b4802505ae1bbc0429435047608643488292843312f4765915b20aa039494787b30f6e2004442851f0176139c10c915707e21354c1c4445804a0a4a126c8250832298c12643f58bae028cb3d42d788be1aec16b83f505ae117c222852f004a4acc19f84ab08b6088c56f445b814e175ca078abb03b1111622f82d704522a7ca07813114f90b5e22f852f08be11141158223004a22d422f85d70d761a041118a4b08b6186c4f88a0b05ae51e2222c45f088a187452580250bea116c31c96fd18a25e5222dc45f0bea17cc41e89f087eb1d0422d8acb230a4acc19f846b096239fc12d864107e92b2e22d940f159604dc73f90b5059e24aa53ec8e10a5e1aec959833f265612c453e4adf938e42cc551c2cb2a4d288613d823f26ad22d689181448d03028c2318e7285af14bc52586bb038606cc340952b08c60b5a222c4452bf120f650582d7036651e204ec6bb23321ab49d2809d226d16b60d983e485af238416b934314c505060a086ac88bf20f432180250b5a1a54510845f116a2a4a510c83d08be00942d68aa3107a029c34a85d715be09a4c65983f1442437256fc0250b5a1a5441e80a711fa4372551c75f010a05a441e80a705b62a8c3c790f294eb0094bbc4961895e00ba41ec0250b5a1a54bbc45ad8b5a2b7c53a845f88b6175c22f883d09162b840a1892b059e258253aca7514d20fbc5464b0193663ce2570c25b04d244f485a4adf8ebe29d49154a2185a2477c51189d91f3d1dbe938905e8b5b16b43a0875f0bae1dba2d6cb0714ea2a5c3b388f7116e23bc44e86bb156e2b14a8d874b28da111c51097350a8a16b42ee8ac094430fcc56f83ef105a049c5104a7582d212f45808b23014e2b84be88a7495c30b6c8ef88fd05520aac5704a75964a165cb7396e914e92c96b42968114e92c8ebe88b01162f2adc2cb951a960f27c448eca9b0e6a2472580c75f0f1e1aec71f918095fb49741494ae19d82674c7924adf8ece23bc44483ef07e60dbca848ae88ac711242b19686922f172cc1789168a7f14fc66845338a66478a56cc6bb095614042da44839e8e163a23fc48308fd2b2e0a195f895770434c644aa39a6623cc6a742d7ac12528416b802e953f04ecafc4a9b8962606a54bc75f161a0fcc546d37d0b3616745bf491d8bae12c45df9651036e06ec48e4a8784a20fdc7578648803706dc2e594451cfa006a531ca631d9929f612d83f494eb2d542cb8b5094d70b444a78a5d14460da485a494f85a2580447e8a23014a282c7cf8b27129d299616892e494c70b5c7cf4a618d96259231ad2890c6a54a204cc4b1074a249439a809894bb0b444b286eb25c9296e3d7807494570d9c51547158b1a1c540ae80d494b34a54a1a456b889215aa52ac5a70b2528be35b80cf064a0842099c023026528b608f939894571904769496d8d7225b24abc38712ad288e31f93f288b7153c22d447788ee4922092c6910249283e2e892d293fb00949a649d383da434a4e4c3191ef9261607490c4930710ac98943959ed64ae204cc099072a59424b6c0d321bd255e18a8f32848b115c122494f81e23faa472c6cb11c924ee1d2822d097521be45e886e91f31d2c5f5481f8d96051209ac02b026a207a462c6bd05a250745269123278122ae1fb98e490df11244a7483f8892193a3fbd46b08e901fe29d807e8fd702848a447a98ba2030c11181af101607623d1c13b253517be2f784b730f91e6e1f48b608c6b1b2c4fe45d38c661ae435985d32aed11be39a93470aed1176237845d0c691db62ea801d028614a23b0c46908b23b32370c2d71cfd1a1e2e881b70c764964503801b199242c2315d0ad1709183635f873f28a916a610080d48a7f165c9f64181a246060228bc77f03ba08a43c744a58b8a16fa225d57728760b640699552887b030cbdb441f81365af21fcd295093d09be1e4852900a209ba1fac2cf1c8d0f56021886e879339dcbc543a98b9606d41d443c780a24b221c2c6c3271d0d5e3a583570f510dfe6048c0b181e3d7460843778a5e09e219dcccf089232ca15ed0e712d10a3686a8cc284db09e4386426799ae1664679406b88ce01aa12ec6af0d6218fc25d4239805e3954085858e846f0d6ca318213a882071c47e4211904a1aba0c0c8e1237600ba012d22d0049052e31486708283143476e413397ee1a4c5fa4027ac423112012d945004a009c2e887431c95009609983c90282009c1e3825d04ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c3d6887b0a3a131484b909f091e3a6c019903e998701740418e9a9983674c65ec2e119671aa484640f981f203fc15c4cad82fa427a655d0151d363b3c0bb933b1e9d32a66b6877e992b154cb8a4bbf952e1cac996433f814e54c45f884b10d922efc8fd86b10e6a1cdc394872f05963dec19f8f7705152f0e0db82d117852e060128b80992743acc35802e980f008cadd4bf1836a156c7bd4bdf83f63b624bec25b122d1db635e8303266202843b645bd94320ee219fc5d7067e25f42de4bc3a4aa593a5d4c4a1074a28340dd45d39dc6174c81241358f320d6c0d99071275e04d257ed73d15f92e8e1b0910e962f1b24509868126552bf60128ba882c7152c0b1953495eb3a5c0cf8ad095d70cac56ed16127812b6e3a8874d180d11f6760912d226244ac7b0847c9597011c99f860e955b16e4c9d4aa989fe49ca52cc7350e6e0472529ca41149212a45224a4f97321a3c5ca49b596d21a3c5b648118f121afca0c471195962e8a382cb6b148608545cb46e58e9226d4b8046c18ebe008c1e7467b81164e7a310c0e124ea4a4220bd19b082d17c6378851e88871ffc3ef8fa087f34e3423d91190cda425a1faccc119865a8466243c982aa62b21d0c1410b790d3608283a0849b1d3c1c6984123a9012e35f82110886093425d90252c6e141c2e9871105de012a126c6bf0886084412687110d4a1aa4aca865700b23e7c012966d13e10936b1b834d049a583435f8443198d0eb69d18070869b1afc319834d0cad0ea65298a4f17d216645f8437f8a7e2aa21a6c34d0e0a1afc39f956c86f73a740b3434d8d7e110c31990250d5e016450394d0849b084435f878d28ca1c3493b85070d4a565432b955300b20d342e285b9049a18821a6c5f1094a097c87542d780b2202c131891684234094b1b821104be016427d89172aa50b4e39d91a102324062108c2d32c6e18cc35f853d252a2094108952f00950b4e27d90252aa616e426982d30e063c9a169c0cf204a58dc02c84350c661afc3578a072cda533a137c0e501c24102136c063011a13bc91e421f8612571a0eac10b02b74c6c7d2415580961b0429883f51dc62a6a025c2d71536012c02c99412fba0b5c54d805500a2056c16a804b00b205543bb81ab069a39da0aac15b05aa0b5c54d805500a207540ad82d5043e0b4c0aa421f844e0dfa0aac02505ae2a6c02a805102b64c5c010826d20220dec35b82d500960164128960304de0ae41a7837f307e055480f89e722060f8439b86ad20da3c7410f8afd17bd0dfe75c82210a5a2ca21bdc025157d0b4e16b815b05a60d8435b82d51536012c02c983f02aa0f841a6c1f507f1055616b8a9b00a2015464a815513b21ddc99342d382b60b5416b8a9b00aa01440ea426f804a0f3c1108a5883ab1adc0d581d5035e4a54993834f1651056e649878905ae2a6c3bb8055003a09bcba5823f05b2033c3c680c500a206ac117804b00b2094424d815b0bb2161411d881107860b4c1bd8aeb155a479c57a42d3869a0b4a0adcc930eee0b5c54d8055003a09bc02c87892e9608fc16c83270f1a47141bd8aeb02b62b5c56a867b15e90d36bbe837f07e20d321bfcc1318221a441bf434d95b6497456e42d78e7e1afca2a823f204a0d3424682d705aa1d845619294873b05cc0ba8e8885af0d34893823f204a280c02c86bf08de324cc4587772306245c1d482d720ee632a1a6d025047e0d343b094d117861c421a6c6bf047e40945018459088e11bc1fb8325284e471465486cb0dca0e743bb85cb0e2e589c15583c713b207547ac834d0216332c154928d25c60eb458b8abe875b0eb455f916f07de2d2c5c98b890f4e2e721d6d3251f7a0eb4c218c9c875b45bc560439da04a280c02c86330e7e0f24380810f073a030c0fc97fa873b4c04412839d075a33fa654c70d0e221ddc1e383c903b204c40fc8ed8992b08fca1383c884db1adc354826c992708fc16c94d10dce1adc3874c7da7024c9254dc23f004a09ea0ddd4410e6e0e9204ec5cb0d7612c454d965103761cac39a860f013925b69bf896d299d317639683e488db18cc8cb82d108da288c7cf8a0b065a299262ac255004a2d22629c4870eb23b5a529ca4f14a531462bf858723410bee89382fb0c1d218e262918d10c518d647788ed113a45ac31a4c4f81ba41d2626c4e7097e467a625c03527f5312607591f125520b6c25e9132988b489442f84f5334257a2620d36b07912f7e65e8bdf07fa317233bd83f0cee59fc3764c3f9cb239b461f8e8702f2397261fce6d1ca2394a1b9c3731d8530f616583009877613479f817b02de39a25fac1dd17ea076a0b6c16d02de05ec7384c39b1720f8223cd549097509d6a3382750e6e11e2619c5010dd930ae014801d04f5309684c84f52141307e011841488df11942378654982f17748e9950896bb2d74a244bf583ea3b625aed1d12a110d963ae836496472c8cb448b5c97e7140476e4beb88b64aca5e1c6a70d5261fa5e0c74d13e52ee65b4821514812dfec4e91a296571af425c8141122d2ca635b88250e192c962a28e4891174acc19f84470942222a462c73906c649a47e2440f86c20d2c36191df28365104168809b081e2834108471d86c2506ca20840d141a23141a4871c96470fa41f58b6e91c71a3c47194d8941b18fc0d988e1216a028447e45e18d1e) (q (ReplayFast.packedGroup 6 0x4542c28081303d01fe004800301f2427474d807f202a0bac7cd83a70b0a4264a858801228207847f183d923d90bae03f901505a646a43d9929085a701fc80a80031cf63e841c194971fc501fe00180c7018603144e88f0527421eb4912807f1f363e847f183d924c101fe00183a726d9002600187370e661ce407c909d018e03146e3909500123c1403f901501ea279c74d90910616427c17581eb03de3f8c7cd858521320dec9d087ad10be019cbe4842721362ab416984bd0bd50dee0bd81c11e9d0bae74d8033010e035c94c407fa12a0bac74d804d213e0bac74d80f72122108418581e500123c14043800301f24274061860500fe05a40bc81731e9e3e6c2c2933b2132286403184270fed01fe043920d135201fc48c42eb83ca002478280f9213a00cc84f860505cb41940eac7b310024b2a004c0f9213a03b407880ef1d36424480a842103ca3edc84f400381f2427400180091b8e13b427484e7214a426484d857d0b065512004c2e51e0a427c0048e9b01de40540be80f9213a1814078909103aa331ca4941d585d6425c1728f0501de40540048e9b000603e484e8dc7000a00d401b8f4f20b60dec84c8eb51f36161c2bf81d486f70b9478280ef202a002474d909f0006035c2c28f9b03c627d2175c00901f23a12172c0091d36427c00180f9213a0b9484b82eb278a57f42c2909885d70b9484b82eb018e000c0628523202a279c84880091d3603e484e93a133a61eb43db82e110a622148469315214a1aa480e909a85cb0bac0638003018a148c80a89e72122002474d80f9213a0dec9d099d30f6e0b84442908d262a429435482e50feb139c84d437b85d6031c00180c50a4640544f380091d36427c07c909d1b8e4f140bd8f4f0216161c2bf931b1f4a17aa175c0c700060314291901513ce42440048e9b01f2427425e84c1098a426c84b843532fa0dec17588f286f7002474d909f1b8e05a49e2817b1e9e015c1bd810b11c10dee061805702160dea291c0091d3600cc84f800301f24274302906502fa1ebc3d987bb10023e8c7f18523212e33fc25e84c11985148e0048e9b213e00cc83287af0f760cce07c9377213900260768f0501f242740049097098a427c07a90150c0a03dc84880d726ee1f0c4428cc70a450026004821d891e4262004c0ed1e0a021c07a901501ee424484f800301f2427406b8dc719e6425c0268009097a130484d84350b6e65f455685a71fc6078410e81a70206042448a85871f35087627480630c0a1fe43fa87ef110a02fc3fd907b06660872004c0f9213a13a407a9015213e4bbc43f887d24761eec685800908e9342e0768f0519ff035c0494cf381ea40540768f0501f2427406b84c5007e4bbc43e87bb012517ae848905b0bd649c4ae44cd19fc6330ecbf909a989f218c84645f189da17c2001c0f9213a428400186d58bfe427a172c0f9213a035c851905f0dee5292001d0a1000642646618f0505ca405407a83af198a426a1d7c0f51d3600cc1d780f9213a13acaac80fb212203d474d808700c603e484e84eb01ae031c0618dc7097a131435486a5212e423421a9553060e1b5440d924124fe1ec43e3954b274217ac0f68f9b02d201647f1811306f51b56170830700c60b0ca3f823120b6406466e8c4f03da07c47f181131f350b96043806301f2427427580d703ce0b944c2923d0daa3a6c07b9091198f1bdc85142e5875e03e484e84eb05ca3a6c07b9091060e4234663887f24761aa4be4909a998f03e484e80d70a3a1304431c6a921350b961d780f9213a13ac06b80330daa1ef443f851d0982426c35482e521191b5601987b119a10ebe07c909d09d6035c1d783ffa13610bc2609060875f42941d7909101ee03ec80a806301f2427466386d5197621fc43d8ce9114a1b641ff46d5875e424407d901503ce03e484e84eb01ae031c36886d510c6425c674887f115214742f384bd0b4e554a674d23b1f29331e74d8033202a021c07c909d029e1eb466843af810e018c07c909d09d6035c06380c31b8e0c3437a904f130a21fc43e887b202a1ec43dd88b9050646e407a85eb03e242547f18e9b198a3e6c01993a12136044c0498169097a13140b39097075e66448d09018998703c407682b88bd73a6c79e905a8007428400185eb2136330c78280f1198d330e85080030bd6426c6618e9b01ee331e848830d060e32ce65990a4998703e484e84eb1986424407d8cc69987330c43f8cdd8f62417a663d015198e1ecc4008cd7af5e427a663ccd7202917ae07c909d09d6331c43f887d0f621eec2f5909101e203ec07b8f05202a3a6c66bc03319a3419484f45eb81f242741858307212a17ac7829377212e417c667c48f1d3517ae84680f9213a371c07680ef1d36405403b8f3d223605a4767905b1e9e0bcc2f54cc781f2427406b851d09823c140788cc72121000e07c909d214213ac3e78f0501da03c4077909119863a6c80a80f9213a035c656805d10fe21ec3d8814f000601c2661c0f9198e42723e7c0f9213a428427580d7010e330c7cd805f03e222e43e7887b115a147425e84c12136164c2d385e4998703e484e90a109d6035c06380c51986405407a901f1d36424401980730f6e332e4428cc78f96428a662ce9b006603e484e84eb337d330e04380f9213a42842758cc51986053a662c0f9213a) (ReplayFast.packedGroup 6 0x5c84b8f05018e40540b4875d06ca09647a7803b2146008c02689d92cc61dc42429099074e18f49fe8afd2136141c890404d9e0a005c84b824504b23d3c01d8365018e40540fb81691dd60d8c1d384330b7a427c026817b1d350e9e851800121324ff484d8ea5009a3a6c1c9912106f70c8428392fe86670ebc74d43319d3600cc21a843321364ff484c4259802e425c02b8365048a031c80a81691b8e092c016843708723ec47e298c88497015c1b2875d03ee00bc2de831f004a070457194f7272d091684882b90566092c7cd80c7202a005c84b909f02de3d3c247909909d2018c000816921461bdc0128f051b8e07047f181e90bd2423411f82452de2096475684bd11d603ba12cc1cf004a2b8c32986512cda11843bf815504b22a4c1178cfd01a207ec52f91952791096630a963a8497005c84b82b9000205a415980c7202a01340128dc703ee03b412586530ca2097cb3687c10226096411742d9952633f212cc4610ba25e2a125cdc702d2031c80a8017212e009415c82b301da3c1400b909721220ae485186f7091e42642748f4f007603bc25e82b327fa426c21a95d933a903be06f9267012503b6247804d0216051c571963b18a2091200bcf05002e3a6c31180ed0f5d005e78284c5007e037c85180ef0556416c3228017214a1bc42f8887f10b22334229869b0b36427a00bd0a301de3c14155905b0c8a131401f824b100e2164b07900b002e426c12c86a92755092e3de937681f313b427590a51e824282077d0a31e0a131422380df21221bdc07c8fe3049603bc28f424b8a1e13b427484e709d6429484c909b214210ec55685d70d3a138a07cc6f7098a037c0639015000203bc7f992370a3e426c85284e509d6092485090950db60c9c837908c81df21f4076c7bb26ed031e06383d8819b131475840c7a14605a40668f4700461d740fe8113195a3a6c000909f329205e47a78049004a44140a38afd0392031c2a59121118a162c4cb8eea819b03347a78179213d03366568e9b02d20004024810b004a657c06380cd274e5e84bb584572146008c1ca85bd15fa265c89040cd82d232b474d80250216657c063820b214203342498ae3213a1874301952d0b164cf4399909507c20a82066c10b02d232b474d80252ed6657a063c48f2ed5025604382d90d520b6c852809106323432004c025028d000e02e81e709d641d43d892908003000478280f1212200248508095202a03e484e860309d6000c665880280070004782833301e2424407680092142025480a81e701f24274301800301ae030c976821b084205a484a83a71955000600490a1012a405407c909d0c0613ac06b8087018e147443e887b11021eec40092ed0126000401e8033029e416c74d82ab21220cc404b40c781f24274262909701de03e484e80c7097a1304aa9909a812b00248508003018e030c06289d101f63c14848837b1e9e160c3f9809505b60b84066908d1fc607b412582d9020e4d3a04ac5830f7a030c06280c713a23c1407a8e9b006603bc07c909d01ae4f5c46c8095212e426c25e95528b070dec7a780c3018a031c4e88f0501ea3a6c3d893a1075f05ec84f437b801242840e08fe303da000c1bd82410186031406389d11e0a021c07a8e9b006603ec84880f9213a002485084eb20be3c843d7830b061a0c1c3dd9095214a42341eb82d90d520b6c46c909a86f7030c06280c713a23c1404380f51d3600cc07d909101f2427400490a109d6416c82f8f2105d21ebc18683070f76429484688d910c503be2d380f9213a002485086d506f6405407a80ef1e0a0024850858301721f3c6629099075e426a2c1c0f9213a002485084eb01de3c141bd901501ea3a6c2f28cdd11510dee07c909d00124284275800301ae030c30181e70b0642541bd8f9b0bca22b4401821b02e6427a2c3c4c52fce4dda2c1c009214203e484e80ef1e0a160c9768421212203dc66b8e9a8b07002485081e701f24274301808709d6035c3fd8803114a22142f3851d0f021304852909b0d520c443e788b90afb018c84c40ef81f2427400490a109d6000c06b80c301da03c40778e9b2122405402e860306660dec84a842106164bb43fd82830c3a26b21bdc11503ce0e9c0b385e502d222b4401821a866703e484e8009214203bc80a860301da035c7cd8ecf1d661ffc3d8807e85d704247cd42d39d4e3f8a0eac37b213d033600187370e661ce40628dc705b60b84175400981f242740049097019a075474d99c10f5a1ecc42f92251002641c84c8585213e3e6c1698fa1212a3f8cce481ef1e9e0ccc291c1c120290cce30292ca83ab0334004909701f2427406b80ed01ea075478290152132161484f8f9b0c0a0ccc3df83dd90023aca066c0cd01ea40540ea90990b0a0f6684f81731f350756004909701da3c1401f80f9213a1314c8388610f76342a066c009212e03e484e8e9b03aa033484c41d58b0a4f12004c0f9213a002405e80bb09d242642c2909f1f36123c74d93c52146000c39b87330e7203e484e80d7018e030c0628dc71d36075480a89d113ce3c1484880330dee27d4ca7810905b60b847f182eb87ba42320eace9b01f2427430281d500ff4a4474d4009a13e002400182eb1d3601fc0be93c502f640541d392091e9d0bae00187330e720bac247859085d7000c3998739074e))) (q (ReplayFast.packedGroup 6 0xf7684e8017235a10dc3d683dd29363a6a1eec00521420f640fd800108710f6609f901507b20ffc1ee8f9a886f217c9128475002a05421ecce9b213a405400290a10322425c20883d91e091046074801700664e843d787b30f76200404994b11f4612f466843d99d360e9e84f909d038e3f8c0f0986e800b427c84e813f000a3e6c1ff8e9b07b20e9c80a43d9800200147cd818527a50e9e0f3986e800b427484f801703e210dc74d83a7244a0f640a89015000a104221bc1490bb2064484b848f0b190e9e00b83a687b3005c9128fa104f10e9e072931e8323427c84e813f07b242840c89015074e3e6c1ff90871d350e9e07484eb0bfe0e9c7f181091f190e9e0e385871e09064613c83d92142427c84e83a71f3617fc223813f002e3e843f291a911321ecc2d299c11d36064485197eb204a4b021d3c13f07fe0e9a1ecc00107b240540fd843708730644117443787b2405484e83a7874e3a6a1ecc447027e0f647cd849f07ff042c024818700110f661ec8e9b07bb02140f1909f213a04fc00b802532be04348a084431fc50f6684e909f0c0a03a400b99c107ba1eca1d8c99721490ebe47983f100dd0e9e00b81cd27623c121b2c01709b2133c78281d5213509e60e08fe2827f04fcca4827927225dac23290a3213e427400b83a7093a5e542428365075e426c2608f05039a40543028a8f15221a4454a43afb29200042c98ee92146427400b82b931ba461c8fa90a4874f04dcca4827927225dac22b846500ae428c84f909d0aba005c000848f1f8642641b283a721360ebc74684b701aa6374160935515410ebe25d993b01a242dc99d858c874f005cbe484c110ca3c1442181cd0b42181480a436594f229fc3488a7a85830b04cdb8a9c85831a44883427984f20b0484d90970856157400b93bf03a63c1401f84c3089a215442e885f0f6e5f249d08333a1320be62488e9a85834e4427d827928ee12ec0168021140909e69c880010ade12342498457214609e48c184fb0a8204a452f81df1d36427c5568fe303f6081480a8f9b01c24f7a094c6ef2132000406a8825060a429489084f7025109e62498e9b272200042469099213e15c42ae909b04f2428427f8541002e371cbe488690f6e01dc384909084f310bc00b812f03aa405412cc1cd1e0907d67d08fe283ab18bc9d040c7a9d23e6a00bc0c7202a096474d909f02f63d3c0e082792122031c80a82591d364f140fb8017213a0b04295800103aa278c84683070c2642842fe909f02f63d3c90481f51e0a036402e81691b8e3f8cc5889d321363fd41bb41d5802e427406390150582184c850852f0bfa09e484882591d364f1484f817b1e9e48240fa8f0501b2017484a985930b60c2c0ea42c1800205a4063901504b23a6c9e993c484f3031c80a82591d364f140fb8017213a000413c852f0a5627e44ec8017213a031c80a8613214217f412c8e9b278a427c0bd8f4f241207d478280d900ba4254c2c985b062207560ea84a50b263f8c4e9909a84f3031c80a82591d364f140b4966284b3427c00b909d0926425c12c8f4f0aca0b042bd80c7202a088c30990a10bfa0004248853921464264214990910c22194420884331e611442cf925d0d2a500c66d4259802e427406390150582184c850861702d2124c84b81c1092214bc0128fe3213207b4c84976b10c2657cb7887f10206438413c8259034d0b0600b909d02d2124c063901505823d3c24880252ed6657c08582f920ee60ba17cc017213a031c80a858d09fe4692160d09f018e40540b7905d1f3509161e382b683eb07d40639015038607347a781d102d2427c0b799611f3507d60639015039a3d3c0e881c3002e42746e386192616461484f8c4102f63a6c02382f905650256283909a802f005c0639015039a3d3c1998017018e40540e68f4f012a3e6c0b7909e812b005c0b480c7202a41743b885fd03ee00940e68f4f03863f8c0e88095213213a4287909f289a62c48518495048a219491d884310fe1f2c84882ab03ea049c2cd8b9105825d5c8908afc85833d0447d90a104b316ac84d41f58bfa07d42cf4245a1325f2423d909b1a7644820fad0a30002371c011963702ce500c72593070d1a029c52b90a4812b005c0639015012a011c2479097213e07347a7816f0aca3e6c0e181d12ee63f8c083905d0ee217f47f190a30a1e00046e397eb0b1212142c08585090224fc97f90a10c3613ac453878d0b56426c67c92b321f61a344fe84df2149025600b80c7202a0ccc0e68f4e809b276415c4017809a005c9e28e9a802f031c80a809503f242540fd90a103ea3f8c0268f9b00be091400b90971e0a037c04382ab2146416c247909904b200f406f93fd0582313a04ac04d1f36091400b90971e0a031c80a8095213e4f1474d90a3091e0d94bea909486cb426407c805f01be021c0f7836521423d04852912119d241fa1b2d09901be021c2ff825911f60ffa12cd0a522421bc44e44095818e40541d883831f36412c1e8909f02de3d3c0e08b1f1fc50136063901503ee005c84b8169009a4cec7a78095213e05ec66740959e0a031c80a81f702d2013499d8f4f0076091407c80df2132018c04a93fd21350256063901503ee05a499d8f4f00763d1c7f18167020600ac00e802904b242540f59213211a0c6c503809484b32c9c4ec404d848a) (q (ReplayFast.packedGroup 6 0x4d9a04ac491000a4264297807f212e10a484f806300123c140e69015038e3f8c0f08089009e001400b80011b8e02a404a933f05ee536c307905b211a42840228235321204bc430855d0f2a0ffc175409585b617f400b8dc72122039c10d87ff2476201cc8490a105f6183c82d82f5008a4234851823526c901fe0048f05039a40540e38fe303c2001403f848d012a03b62498e9a812b17f400b80e104361ffc40087b1012a4a2c82d4095a4b613646e38b2105e60bec848908d184a41e203fc0091e0a073480a81c71fc6078400285fd002e4274074821b0ffe1ec403f909d012a426427480091e0a073480a81c71fc6078400285fd002e03a410d87ff1126427c13c8f9b07fe15742d04095999e002478281cd074e4052008c4bd09aa1fd428e4009800a17f4004909700223a6c04a901501da427409fc0d9002e4e8420887b32142200493c40ed81da3f8c04a901500223a6c002909f01b217f400b800127421ebc3d987bb1002086cbd781e52142425427f8f91130204268469319212103b604a808f000a1744b6c409580223a6c0198009212e015c0028017045207047f180951f36042c90498b101da42741988211097a130484d859332fa058cb1d814704ca4b6a076c0d900ba17f400b86132306428484d81d513a6426418284fd138d025600b81e9012a184c8508fa10fba1fc4cc385a70b56460c84d40959d3617f484e90a303d200cc06c801704224e8425e84c10f5a1edc84d87ef110a661c2d395532316139485286f10a4100460049097000a005c6e3813f03ea42740c39015045207047f1848f2146426427480ed1f3607a40848011235a419c18293fd224202544e340ed804a0ffc90480ed08ae092c159418783ea42740028009212e04fc02b808f0ba217f400b820b0c3a18949b8878d03b20434100848f213213a413c8f9b07fe061c99d845d21463f0c01182c115f909e60f18eb3086e1fea0fac0090323124c84b413f81be00fe249909c8013023c00280170002002406f80d901ba036c84e8e9b212240541148223055614ac851905b13f219149d590b32c6e28a2004d09f088e00140048f9b027e00fc0c88e9a807f3f8c01f80050bfa005c10893b126064e8425e909d21361ecc27d88011f46405430992090eba6644c5881858b26162a09fc0091f36111c00285fd002e371c0e09015027e42642148185098a130c84e909b03223a6c84393a121421eb43d9860f10be200410d869d01760fe20c8c95d07fd061601f801704223ac474d855d07fd04fe0e0901500123e6c01f80050bfa005c09f84bd01261efc400821b03ce064209fc1c1202a00fc00285fd002e04fc04987b90f7e214c400821b0176079c85095472026426a09fc4c50986427409f909a81f30094b114009800a00fc00b80f910ca1efc00493770126426484e84bd0986426c2c985a7027e3f8c0f483aa827f551c0e090a1202a421c17c40f9800a17f400b91a910023e8475985231fc50026214803f0bfa005cc83990908ea5f2484e90a1017613dc84d8613214a40549c382db20da32f48484005802e04fc0028009212e03e40c284bd09a23c1401f82111d3612441ff90991f3607d404987bd0f721f7c6228fa1214258347f141f5800a005c0c284bd01f213447828009212e00fc1088e9b0922426409f83ff1f3602c406d938d202a21940e091a903e908469d080d92759061600280f909f600042a090a3030a40540e7821109226644b1d81fb0251084627d80010a82371cad241858012425c09f800501f213ec0008541030a084484c842900c63c1406d90a3007e021c00b849b07fe3e6c0f1858d2c1a3f8c0848fa129164dbc3ee87e50f7621a4048947b057e32ca108c20b0922164c84f8e9b0b96421c850954703b10616377800501f213ec00490971b8e013c0e990e3039a071c26d82db202a1dfc3848fe303c2428c381909101124294073830d236a1e4c19940f9a13e04fc07c83ff0012126c0c28f051d36425c0e69015210e06462c290a0830b04fc07c83ff00123a6c84b909b002e4c0a0adc30501a903e684f8f9b2136002484b8005002e03e424890992f92218443287bb23523e847f181c1038e4054782803f01b6574a07ccf9b21363a6c00490970072005c9818f05039a071c80a8fe3121e4192004c005027e005c02b8493091a3a6c84c80091f3603e484d81d52f923c1443291a9038e07d207cce9b21320d948518001086a13ec238854104222b0c0944009800a015c09f800102160024267843509f623842a08471042228bc9da4009800a123484c84931d36005c84d8009038e07547824009800204fc0028009202a3f8c0f0848d2132426c27784931d36038484f801701f2428427f820501aa0c143e440f9b30a5eba004c10b00ae0022002c13f213a427c0c8909700ae056c3029015000a042c004c185001100167cd909f01f242740ad8605202a001485081fb000210e424e42598a1a035207cd09d0322425c0ad909f0c0a4054221801709da13a4273851101f2429484c909b2122123c74d8cc104b1056e00290a10322425c84e813f1b8e0f640ad8f9b04f213a484c848f01f20ae20adc0570216061490481470eba0d649dc857f02b509e61ec844321320f740f482788887001485081fb0322425c84e80170002123c2848e9b01ca035418294e904f1) (ReplayFast.packedGroup 6 0x4a424f412b914a217c27585ff2136005c2818507213242943788f950cd61b3403385a50da21d8c2f1843123724722094d09f009a42742ff8e9b09d6005c0028f4f006a01c43db88850a3a12f4aa985a701df3a6c84f909d000a3d3c00b803500e21eb491290271f3603bc3db88850bfe13ac24e8187214503be0028f4f03ee07f41699014809b176484f80051e9e3a6c01a8017000213ec077812b0a8201c43d6885f244a21ac8138f9b009a123484c8c25214604a423d81df040644843e490950d520c42026c4fb0002150484f80051e9e005c84b8565321242642c99439009a40540d0860115050136377800125fe0c1437390a509f21b7c3c0804d212904ae0028f4f006a005c25e84d104223c12077c5fd213e00147a78e9b006a005c03887ad0f6648944528843204e3e6c0779499212d03be2fe8e9b2306169c2ec80051e9e00d400b80012146123484c8c25205a179485281f32622425200ac0151d36124c0664015819a00147a7803b002e00040368211274223cc25e87ad0f5e0b6c42f87ef23fe64c484880151fc6041caeb812b0aba0dac12192fd02a6194c0028f4f020e0004abb94d106360f44356901b03be069200ad09105b600147a7801701de04fc8529577091a4264a3d8427002a577ccea413f8002054a077d09105b601640028f4f002e2a6c11f86530ca20bd40028f4f020604147528f9b0d5a07f40ab40cd82ce0ae40b383ad05b63a6c066833100b200147a780ef020e3f8c0828f9b0016040c09f909d01be00ec00b800104224e8425e84c10f62426c21a8ea5155a08fc850908d09d60ccc80a837b231e429484a81f30cf5059e19880051e9e03bc0828f9b020e3f8c081813f213a428c00b82ab21221bdc0fe808502ce65240118aa6866304fc047800120b60cc416d93ab05d2424418d835086630eac0028f4f01de0054066909d01be00ec04887bd2476123c19843ab87560eb674d801711e50eae1d58e9b000a3d3c07781051f36041c7f181fd002a427406f803b011e005c00093ab13f201c43d687af10be1eeca58909b0a060cc6033909881df00147a7803b002e03bc74d8331274103be066848f213a033484f83ad000a3d3c01d801701de12f41ec812d0fa21f643f7889907ba42841fcc5ff0b410f7621a80051e9e2ab4cbe8fe30b4e5eecaa8901503d61a8484a43d9a13a037c1d680cd086a426427480ef097a15741ec90a31d5a0f7437b9091055658da1eed09d213213a406f80051e9e00ec00b852110fe21f43ea87bb26e50f6625e909f002e00042fe86050bfe405485086db03f62ab4182822f1fc6062c06340efa13a4264274909f075a037c0028f4f0076000404980ef0f7a1f0c91d88850a3a4bbc2ff9015214211ec36d90a30dee44841909090875b033400b80051e9e00ec84e909b0982084474d93fd04390cc619888f2819b427484b8017000a3d3c84f93770f7a1f5406f856526be0054066413fa13a037c0028f4f0076005c84f813f212e15949bb80cd0f7a0054200413f8dde42740028f4f007604fc84d84c109ce03ba09fc3ad213e1bbc84e80051e9e00ec00b813f214217fc2759493199d04fe1d6909f213a0f6480a8605027e333a1ecc3ad0866333c1e9c0051e9e00ec00b93a1042212f42c98aad0b4e04247f143ada13e1bbc84e80df000a3d3c01d808f002e426427480ef097a130484d843507a640541ec84d3155a16dccbe8fe30aea169c1ee8e9b02120eb21eec4350d42012c75643d9a13a4264274909f0dde005c85085ff2926148474d887b188a3e6cb93905c87a713a40028f4f007603bc260909b097a037c00b860520f62204400821b1f46079c7f18aad21410eae74d905b002e606484843a7800a5764000805309aa10d4238983510150d968c5844a8667180c09f4109800a3d3c08387ad0f5e1fbc3dd81a7000207b40f590a1212a14144ff89d902110cc63d791ff05eb0fcc0954191800a3d3c0838017213e0bd49af81911d350bee000901b09f600147a787f325f20bec84889f9063e0f4a17dc0051e9e041c0f087f3034e169c000901b05f2429400b80e70436427c8c19097000a3d3c0838017057e4d7c30087d12142217c2c2909909ee4e3217cc01706420cb4848828921290bd60028f4f03c23aac84e80e10fa6425c8c185a71d4d0afe0f080051e9e041c7cd82bf1d36038497987d30fe6425c0d382eb8b4e460a15fc0051f363d3c08380170926425c9af87d1244a63c2144c0e725c109960028f4f020e13d400b88a70b4e460c84b824bb21207d6bd3935e830f000429087cb0de2424414490a482c7005c10281fb1f363acc80a4095b3824a74626407f89224262004c03920c9001600280091e0a061c00b807f212e025484e81cd202a071c7f181e10bfa03a410d87ff0f62670474d8803110a48ec3fd861d03ea058cc83909882c7058c2c9851d097e426a0fac01700fe425c04a909d00123c140e69015038e3f8c0f080050bfa03a410d87ff0f62670474d87fd0fe2169ca3b998707fe3e6a0b1c4ed09ce42940b1909a830f005c03f9097012a42740048f05039a40540e38fe303c200142fe80e904361ffc3d899c11d36200c44287fb097a18747ce851d09da42940b1d19b0d5242549cd908c812b01fc84b80091e0a073480a81c71fc6078400285fd002e025474d803901c2)))) (q (q (ReplayFast.packedGroup 6 0x3d3c2b28043002e48f43e38ff90faa216492087fb089a12f42618f05008e44cc16d828926be424400994db1e1a423200ac05d01c247bc0044011a13e4284105804d213600140008207002213fc4f1908d002a425c21580951d36068402e80e100121eb43d88853132e429433d965f03c2078c2d38fe31f364024089928d274d02568508001012a0ec2054c1071fc5025600a90a1040e000400884ff13c62604848908d0626425c85186f300fe67643319740802b004407680e1000a3d3c01a90a1040e000400884ff13c6427c83287af0f76025478280912756005485140958f5e47fc3d6924f000a3d3c01a8207000213fc4f1908d002e496c4cb8aa905b642941828f0d058a004c9574011a13e4284026909b000a3d3c00b8001213a033407486051e0a265c85281091d3600d404a90652926425c3d687b70dea014c92788852122004405494db078e0b6c846905b046a3c32084d09f213a00048508997214a03a40849099009a426c2178129214504ae25f975c82531bc4a3d923b10fe41ea084c001132e4294103804d2136142406a831f21221bd44c18108815b000437b86f1212249ac852404d809a04a40568109891e425a056c1290876140c0958fe3015a42840f680051e9e041c0848f05213e005c2b2935f0fa21f643f78899034e169c25d84d107f24272094c0ad2142427c84c80051e9e04ac7f1810702123c1400b824b074e425a026c0ad214204ac7f181091e0a427c25080011b8e3a6c026816701c6038484e9091202a13ec2688129213207441328709338502b60848f05015a029c0028f4f213e042478280ad09aa425c2b2998b029e2b5a056c505000a3d3c0958fe3020e0424782909f002e00040ad9097027e02a489980211d364d7c3e984bb0fa202b42d39378827f00147a7815b212e010c282812b1fc6041c04481091e0a005c00082db027e0084023805109763a6c82d85a700ba3a9c80a86db060a0b2c84682350586206c3d88797338201c4214909d0252426209fc15b212e053c0028f4f02563f8c08381091e0a427c00b935f0fa204fc80a81d1030d04fe0028f4f213e04ac7f18107002e4d7c3ea81e11d1e427409f8205057d061e35e8fe3000a00040eb86db059642349cd9095132e1abc9db90e50825056e08483a71e09053e09581091e0a427c0028f4f0002061c0a7856502b5061e09581091e0a00147a780010086056e84b84d524aa202a0a7c0051e9e04ac7f18107002e57540a7415394160f920a7c14f0b4e0f440028f4f02563f8c08381a8829f0f44282812b1fc60424782909f000a3d3c00b80012aaa425c021856502a640540a786da82a7041caea92f8829f00147a7909f02123c142829555212e1594021989507a204ac7f18107002e000418282d5211a04b43e8924f2736056c1629095046208d416d899720b655dcb2b412b82a6427484f81091e0a04ac85085050b72555484b80051e9e1594021814f1f36070c80a860523b1056e18283d105aa0b1c846414f825642842dc850502123c140028001022640240e1814f27b20d8494683b8829f0424782812b2142070c80a85b92012044c2829555212e080400080d502a6427484f8047029e12f426b815b05aa298c4cb93b682b700147a785650086109c21d844d2132216443f92ee829f0424782909f02a6427409590a10386405430285b90a0a555484b80051e9e159400b993b2a8e109c44890988257054c84e81091e0a427c25080051e9e005c2ff8167038640540f3818701d2086c3ff87fb10061f7c4498885204e3e6c0fe8113029e425c26a8cbb02b6140c2be812a82b700040c880d4829f03a42ff801703ce086c40188850ffe224c3ea87fb094200147a780011d5232ec005800d0256056c0a741679d360394026415382ce16ec6e3800102123c140a98a5f0002406c0b38dc70002042478281532142134484f84a1038660bc80a81e7030e064474d80e1009906461828047226600bc16d82cb046247ec84682c330560be20c3c601000a3d3c00b8427086a10ec84b90990aca22420b3cdc70002042478281532142134427d909f000a3d3c00b95550b2612ec0e190972132109c910901482a713442dc8201155a00ac010863f037e02a435e941d0c1e495a084c005011e042480a81532142059c7f193eb2c19059e084901502a642840028f4f019a427c08381e1057e081409f87d51d52064484b87fd23061fc49a8413f8ffe0bea084d09f000a3d3c00b81671d3603649d0813f1fc61f4c08480cd05d6425a09fc1671d36005c84f818721324e843d988430f5e21043d6885f094204fc85080051e9e16e40669183212e1594214938d2c56168c22884f70d221b920c3c4a102ce04fc8508e9b08760f4a0b3c167092203320b3d099213e00147a78017019a124c84b90a30aca059c7cd818b030e4284c84886110ca47fc42195d70b463f8c0118f46830f062c83b4167a13210a40028f4f0aca018c01d8087002e00040828167214207ec0fa938d2c5602ec8908f8726de44dc3ee87e5211a210444c823508a249742d14167a04e46acc844153894204fc84f801701b6079c30080cd0436124c3ff90972476642403f413f9d360364026412989a2124474d80e3048a4242026d09f213600147a78e9b006a017400b804d213a17fc275807129261eb43d988430256) (q (ReplayFast.packedGroup 6 0x2db40748023028a2d1c36590f9175d03a60638b851742230c5bb9223033d036e03f80a72a622e3a066c5450c69031ebbc80c7306a2e82063c0c717322db48e78a45042a1674066876711ee22dc30485d92ed63be4223953f174d03363218395112d031e8e780c713ca17344628ea2818f4e145d38ba12a7e111c4ae40c5821a62ea056c3f707fa02b2057ca47082a608c1fb80ad87f628ccc7d8a3481534e0451b40958bae082c22d80a70d924f8c5f585331e02632c0ec84fb060227e40d7843e80ff151449a40718e923f243384067b3220612010c02d004209ea031c8970e21013605082fe808731a40129360807f142c2808494802f1d2456d4011805243ba005c1891d41001606283210721000600280012141001602190970022123484e804d213600142608f05001640540e18fe3007e3a6c07285ab01dd00060059015000a010c84b8011091a4274026909b09823c1400b803f1d3603940e18fe309ce00040fd850901aa161418280c6800b005c01f8e9b000a3d3c01a80110086425c246909d01ca01c43db8885009a426c27390a3213e002c80a851d0a3e17fc85081fb0159010e0028f4f007e3a6c01a801714b600147a7909f0aca005c01f8e9b009a426c21580350016405442091ff089a130c78281c301524d7a01fc011091e427c031909d009a426c0028f4f212e010c21584bf0aca113401f885480c71244008c00b202a013484d80051e9e005c84c84ef0022018c033818b0926425c84f97730aca4e3443090a3329247fc545935f0046040c97a40679d3600147a78035009a426c84c80170f21018e84c804d213600147a78017213a5f2443487b700c6527474d4063809a426c84c97c9247621fc432884310c22104436800b202a018c2fe80051e9e033478281c303a24274008842f09de005c3d0909f025616842d290970aba428c3e5802321224bd415584a72c6e00acacb40638016405484e801100ce03940314067809a426c84c97c910d21edc0059015002200147a78017291a018e82e8e9a80230044026909b21325f24026909b085e13bcce68860807f214c80e40119f36013484d90990022425c2618f05000a3d3c082804d213613bc0059015002e070c7f1909f03d24d7c21b87d080233e6c008909d213200fc78280ed009a426c00b81d4807f3e6c008909d097a013484d909909de002c80a80051e9e005c6e381c31fc607a401f909109263a6c01a80e300e210dc3d6403f83a2014c99f8709230a5ee4249819c802312f40028f4f020a013484d9099085e018c0059015011a005c00084c1097e3c1484b880b03863f8c0f4801101d6424417882f7211a416c8d6823526dd00460f480051e9e041484c800b202a013484d80110fba1f7c3f8826d034e0c142d590a103f6274428690a5061a0c4c84882f1211900460f480051e9e005c7c3400b801600fc84e860301d2013484d84f1000a3d3c0089097008610ac25f851d10fe2164b0b909e8023019c84c803f0016427430181e7000a3d3c247909f00223a6a033c03f001642740f3804d2136005c217909f00ce21944009140807f427c026909b011a00fc84b800b09e2079c03f80151d3600147a785650856005c248812f213101fe057807f1d3600147a7803f212e010c005801700e21ecc421909f0c02526203fc04d213600fc84b842b001600147a7801709224264910909e807f427c00581e7000a3d3c30080ed002300d4172400b809a426c00584ef09ce426484e8011091a425a008d0a1009a426c00584f3214a427c0028f4f00223a6c01a90650f6620043d78841017613940008565085611342518ea71fc6080417c80d48023013484d800b09de4264273812c801700fc8528011212a079484f90a1009a426c04680051e9e00040058e9b006a038483280950f5e1ecc18583110f7620048489137027e058c1008f050c0a3f8c178909d0fa6496c84b400b807e42940089095213e4284026909b000a3d3c00080db001604241858311212244dc155820120b63f8c083807f0926428c84b864508563aa4228885d0fb101fe0028f4f214200fc85280010022425406d800b02120c4489b82011fc6041c1028f9b03ca427c00b909d0c0a3a3c13c821d212d002e84f804d213600147a7800b00c6426403f909d091e425c2b284bf025101fe031807e81b74284286909f041600147a780171b8e03a406d80e7213a3c14848804702ae1c1c99f820521460aac0cd84931596416c32e909729e2191424585651509042601f90a50022425484f81e5009a426c04687c70f7622e43fd813f1e0a48f442c801705124504848909d0926428c0849096827f07940028f4f002e0334999828905b641b4848409580ba025201fc011212a0c640f2909f009a426c04680051e9e00fc74d805d006a038404ad1ef20c900fe04a90970022425418c909f091e4264031803f03ca013484d808d002e483a04ac011212a0c640f2909f009a426c04680051e9e159400a8e9b012a002c0319099025212fc096c491213904a6026909b085600147a78043002e113442d87d702590256026909b011a427c008909503ca0c6400a8e9b012a03a406d80e7213a3c1484890a30212215442f99d900fd0426026909b085600147a78565008611442268645097a0f1c82d4095809a426c04681e50632005474d842b000a) (ReplayFast.packedGroup 6 0xc4601682fb8d7a190416782f6859b00bc50582cc85f35b9c02d42f585ea0d8c0b342f78d5e43a435942f5abb254ec320863f24650bae2479922858f4ecc1ce82c685cb1ce42bc42d79abe1dfa169c759091109660fd8258858f39c40be8f88858b206438f856a858700fc76d42c1b2be044476b42bf804a06a2159c27b004a018c0938289023e5762099cbfd0d2a04ca144cce1336a4da213dc2c115422a6413cc69515f909de2a58ed684db01644fe42678f121b0cb7f4265804a098e1f7805a84971df4ba24245804a2e0a11ac307046a52ca121c39b290d087601283ce842325b4b1b41f5917a11245168f5e83db008c3b141e9804a10fa0f0c72111dd075645e93991236193a0e8c1e50511004600e8010837f1af461e409d813a24720d4c0e91759069e5698266834b18fc23f41a1a89a1ddc4684069806e01a410f414b8c6e052a0cec02324c50646168872d316629920c5c1cb23bd061e1358810829718cc1d2901908da2f9202dd6eb03222dd402d8043030e2e54224814b172e18e455b86bd03162d9ca0e83a5173a1b2c37584a10e3a2d0453296c106d20d9c48288750996131c047850f23be23f41559019216a11fc24c405b956e1af40a58b970c7206440ce875300b6444c0508fc5005a0b3c35984bb17865baa0cecab70d7a4f340c5878e80b72adc35e805b1f8a0b3cbaf419b94c25b0203fc889113a01fa0c8c19102962e5c55b8a6b2dd506460c58ab70e3a5baa0c5cab702962e5c42b96ea830f052c5cb830f156d052e0a596eb030e2e6c0c897dd149d061e55b86930d222e641688fa91729052e32f8b67173a052c5cd978111da45ac0c38b412d82596436585d9030a2adc35e82d1232e63e4a0e8b95164e1cd40cf944504b9061e55b818b17321b0c0a58b9b173a2d9c0c38c1f0d96061455b836105a2465ca0e9441172a1cd4394872f24ba094418081b3014224520c5c65f02962e6cbc088ed22d62e740c3967482972e745b397dd1732052cae19675030e2d020a5cb9d2fba2e64366874d120a241c48488bd11921e940c58191172a596c0a586fb04a209f419783c505650646c1a8ab683172d9c5ce97dd1732062c0218b4103222e5448487a50d9a197c55b8637033611a422c8a030df65bac21187610366282c5939343187241620cdd8f5156d06461fe89090f4a241445e8ab7248626847628251088e3d2c5ba418b973a5f745cc86cd16ce5e845a095c3120a241c48488bd11921e9423b8b950c52268437c9569088e143c9634187956e0fdcc7d8910830b0fa40a741678a962b820b1d28d21a1053e012814e82b7268445e88df117645ac366967509525a84ae199270df5053e5aa83ef181d051636686932ecd04fe0118063027e2bf409382c0827f008c9b4412f804a5b12084c109159d02be012842d012902b60128a1c81530fbc0128095812a04bc04a80af148a292423b8a41290a02b49c88a38812b04fc52080a9148e1d5404a413f946e58dc1359380812b02bc5249483012902be0578a48825f291c05489b1148102bebee8a470152290435f860d015e11bc54640afafba291c0548a41015e26c451d40afafba291c0548a410c1a28fc35f873f0e8e1bbc51b8765047658dc3199025019a23bc4768a430d8a04ac2238459147a22248b588370ace5a1c74e8723023e28cc1e791b72cb243e4c8b85d90d961994a8e848d091e0b5c23e4095815e28e451f97a1146e10fc51983fd07e2287c0538095025e47544868851084a0cbc8ef412f8bb21774a188a3c815f291451f85150c8628ec2248a53148610fc51b8753097a1cf446884870eee5e84956863d07e2287c0578ecd164e4db4bf68ac301a902be00e807d2df60284c0f849b2f72077439c92dc815b02a45238a3f0a2a02b4a428a3e815b02b451e854b0bba436c5218993026e3dac95540ad8c861cf4377854b0b8e51dc934844714a6290c24392a5002223145de40a9815229243af843f148e28dc056812f147202bc09f8a42815f0b445238857333629143658695015d04fe523953f088e1124bb58a3a825f067c04c8023183e301c51e92630d9617744768965283a28fc8b58a430e52220cb3a8a44825b11647e3412bb132195a094c77f0e5a0f7a084cc5517f1041e1648b16820b00945a341038bee50c2077d12312c903b6601868f17f1031ebbc964d018d03a6bbc9835018d036e31983a504c609dc5f284b9005d031e5d080ed174e5c045d080db173203a40768ba70c521d240638b8511de23d447688bd119620645bb819f175e040c2cd8a4523822db45c785450e4a0fc41a98abd014a03bc23984810ce619bc13e86cb2f1247ec1fb802f2b76155c76841039742036c5cc80e9018e2e140768ba70c5223bc45e881916ee173c297889d111223b43a49429171e18ac2a284470e4a0d4c35d84dd094250040d18b6d07d20fc45ad9441157903b607480ec81df031c5c296af2b32176439c8baf24c656ecbfb83fb16b503b65d7926311da488c0a2916b168e1b2cb608b6c81d3036c5cc80c7170a008c44b8145168e121c36586eb0dd217445b68baf337643e42cd8a452ef2650c38a86112819036e0748ba1174e5c04477889d1112031c5c2981d11862ddc2cb85fd0ebe2db43c783f1157a036c223862b0aa62a5c39487e281b7031c5c2859701b503a60638b850b2e))) (q (ReplayFast.packedGroup 6 0x98c0c2808d010e0ec443983aa84c7046404d80a1072226b4a20835b04c50e46044808b28821af40dd82d10e6e0da481793b71fca0f8c45a89971faa180c7f44357811202344fb89b7143627a41ca94370bba228c485965912fe0c961b094408543046415085cb078e0c944db8bc307210c96053808901162f0c1e283cf06ae3f947fb82f305e20c94c69876c86af14541ab43cf814e0f3c28a89cb07f6262a1e7c089011a022c7fd8fe505e21aa47f690010de63ffa1e3d02f10910f164c483eb075b00944a542a19786061208cc2a10eea04641d681b1036a026c05088e10d5a1acc1679137122d0eb61508789014e023404383ad030a0ec443983950757502c1d543b187620ee64d383e9131d0ec644d8089011a50dc1b343ad823202840d981cb91c20e9208cc1192c1a02844be960d014e072cb0690090b261cf43aa95c10b2a11e4068961087570d5c4ce41cb814e0c4405081ca85f702244bd89cf236227820e5c1b31fae00ba0c2c1851359069604d80a1014e2f0c0d781b305a25804077831111c22dfa08cc2a12c1a1e240e181cb0142029c0d2811932a60bec48b802f0b2645d4b4f41a5ac1a1e243ba81a508825a7a17dc09b014e0bec8fd81b1096e448c8c341198386072c050873d059e0bc4355802f22ea046439d87570ea61da4c8f4395936e0e461f4899486cf266c1f489be86af0fa44c542a183961cf4a06428f804a4fe42d84245804a258a0f5c215289106f60128ac483370b4435e892503764b0c35841018e6a15442a6854f062224ec2f9802e818f0fa401283ef169d010619981eb018e04040de804104760914147926311de23b41f783e922d607540128ab32d06066c59e41d58892230c0ea805a851f07ac0638101037a010411d82658d2a00941f780e8848b0fbc012824483ab07540a7424580b62ebc9688b88837b0ccca9f8449037a2c3c1f48c350d6a60220dec0432e0223b48b58691033e0ccc32183ef07d206f45648b3d0d6a2eda0dec3ef07fa6394012951b16fa2f0cb4140418202031c0f581bd008211241f782448083010466f8cfb18021e9c676802517862852020c26500820fbc0128b4480830f2cbbe83ef048a165c34591db21f223bc47688bd111220dc2b1856700821c8c2a48547236e6554aaf82330f3906f608080c703d60ccc1c88b09165e2b342cb844907fa1e9c4808b132f320a3a080c0c706660c64bfe976b2572111ca9f88f0818f0ccc06383192ed64ae4223953f15dd031e0f580c7191231cc46186910d2a325c11d8c9a818f07ac19980c700862b9c0de8c6f0d2a00949318b632d0623d41f582d10f4a0404472999a837b031c11d8c6d24ba09440de8237804a5a0a0dec333037a2b9a063c74703d61124a9f823705420d5c2cb91db11de5a2c45e8889023e158c128836f28c6031c11d8b6a86af320c11d8c8485431d7c1998695124e230c9318e7511de1ad4437805a846f07ac224953f046e2f34641814f054208ec2438c850d2a56ec1ab85d92d5508de224953f0e8e230c2cb869523b623bc476968b117a22248b588370ac6159c1b7872306ce08dc5e8823b17a508de11b85df215d08de2018785071a0c5c9c4955e83d7067c19981eb18ca316c572831918ae165c8ed823718120fac0128b60846f1af45e18c590bba033439b97f683d7067c19981eb06325ff4c0841eb846e067c1998395075607ac1cec3e907de0e720f5c19f075607ac6508bd90d220ff4add85dd193e2f0c1c2c3e9183507ae0cf859723b623bc47688f7113a45ac45b838517c225c44b983ad17b6177494494ff250e512489a96b50db207ac4c343ad97860fa45da43858b2e476c476916b033e0ff487c965931ca1b2c2ec91fb07de0fa41d685cb1d1a4b3c5e1891718422d3c050917104e606fc1c28c22875b2dcc35a8c1c87572c0c5638af707fa165c48085d90bba2be42a9944515a90e560cf839507de0094b914395847608dc3af819f07de0fa41ce8395074f1a5415f439d96f61ad461343958d7a18e493188ed22d60e542ee80cd2f390e561f483ef072a009459d439587fa4754b6085d90d9632544b28c1c846f067c1998cb515f62f741fe8237047632c44fd86cb07d225940a74237833e0ccc57d8caf24ba0fbc1f4825100b608dc0a741018c861d7cbc28c6f0512302c636851524ba0404a5f4391833e0ccc57d8b1b2a7e111c224976b00850dee0128ac080d701ac31d81b70dc2054a199c3f106660fb41f98367804a2d32199c33306ce00b40b3436786660d9c0a1813714161b8453188e1216e4b9459397f5065a52d21b3d5d906670ccc01283f100460fcc02d82db16e22d8c0ce837b13e202741b08a4a86670d9c16d83330d2a067c1f9802506f72adca8d88c32e450d9e11d819f05b60fcc22286912e0223bc45e802506c75c8c762951a86670094c1343319ace357437a8d6e864345fc00c431985ea4ae418c431ba4fa0c0a18cc319004a5dac233845708ca111c9c882f50a96264c09b802f06360fbc1f4833106420a5a198c33106422c8a198d53f06222f0c5ac431b86320094bb58465088e0cc45918297063654fc5b5433185ea5dac2338457272239fc190ca0b2fea0bea18dcb23052e54fc4d94319a39e0bd42a587410eaa1dac46887750eee513476b848502ce096ca7b82fd230e47ea189c02531cd) (q (ReplayFast.packedGroup 6 0x1aa427a84f1016a176405b98ab016610ec00580aa81671a9405940ab9e2e3c0cc55903100762cb4085927b00aa3a8401785d5048207640fe80ab246902de35286a905b6134406d859330f602ac2e5893e801702ec2ec98ab001602dc26784b11e564fc43d680b31dfe052c77d811303fa582c32d8f4682973c3c9918b2d24f64e6c79440b38166399a05bcf0305b6164c2d380ab1df655ac2468f2b204a4fc408b87ad165a1fbcaa8400b816202ec05b8593091a002a08cc11501860fc427884f509f202c427285d922aa390408c915121fe052c27c912f017605a40c6818920ae4c847b9414ba25e052c82b80fd01664bfcc67815b261e233c1c1815282b710ecc1783768297052c089810b200a4c8c7b9414b82960e0c1cf839702a70e8c85585810e76245435580312696435a0a5c43b05b63d1c10e90050eaa16049918f7321c63e94c01411989f213d48a884f9018604542ec84f122aa0fc405884e5225e0464154908b006e0a8cb1b90ab02961dd43be86bb0d462344a7890d70c3e4d2c0c68151870608720a5d15f05b6093c31c86ab091a435c8a582e30c8a3cdc6458c8d09a240bc3498593051e323a08cc0ff09f2139438588d1068e413497f81fd20ae40149918f730312059410e411589f23f442788fcb01860b6c83681151f69045e750837926c5030e1f884eb1f9a13c427a84eb09f244a48ae9153229e10ec2c085890232030c0a58f6e818738d416d810b1f4a4214352873b27c20dd406186a9219e0b8c79897bd022e50f20a5c4eb1c6a13c48a984f922ba052c82980b32a89052e01a80bb02ee01ba08cc4eb225202ec0b4818d0c42414a08ac6a91f560b8416e8ef71f32036e0288180807705dc01d400b811e3c0c17090c928ee4fc43d687ef01b62cb4085800a81b7169c6f095511fce02ac0b4818d0076408a05bc2e1006612f426790c9275a4fc205ad14d21e202d479682e10d52432a05ac2db03020144354908105ba432a059c397022a4c3a01dc03b03ce0eba055cf47072e54e204ec27b05b24b040d3868f15f9026618e916125c9023627f85a8811700340ad40878d7e06dc31d863302560f240a9400f80fe222c459942a801b046404388ef001a07b43a4922307950036007800d077260d44a1400f8322003c043800d0772098c48296c10d96465c0c2400d8772003408c8191001e021c477874b0ec61a4c1e5869504c6241449e89652e262822006c00d001f0644012808a801b098c043890511de20e408c81910e961d8c04683fd2d821b2c006866501325e0c8cb83f10729003604388ef032204648b4884d107202ac007800d016e02cc05a86dd11aa212c3ef924d10520a141c5815102e6578c21240998232021c477874b0ec620e4b8086652f060eaa046c119010e23bc04683cb2e0228241319637204a052c1b383f31285023650d819104c6215c0d8408b87de251a043c02505f60c6404340898d7612ac56c86ac810f0ec406d809d113a0464044808d010e022ca00819d04ea02644f08025048a0b440cf8023014e3c4204cc09904c509d60468089113a50044e08025129a0fac5e1898a833b027478380250c8625341f58356813b0e440c883f112660e540468089113a500449c83eb013a24ba06dc27501b606441dc8185804a0eb206dc08d011222741d8940101b658dc4f08bc3004a061206dc4bd032200941f7889d032225640ce83e901b625221dcc3f1032109d643a827507610e4649b83f307210ec60c883ef07210bee17d8190875b0fbc49643ab804a256213ac08d010e51ba122c89d011202340ce827507d6091213ac89d131a0fac0ce4245a802263a0cec089011a2544a00895283230eb4b208275032226dc08c819d11da45ac4df83c531f60fdc60f96750489067608c819d04eb0eb4b20836b04ea26bcb26964484eb04644b7874b032226dc044808d0d2a1d8c477889d04ea2f0c4d394010632268a0c8c02512960fcc49883ab076200944a5878d0ba250340c89644876300944a583ab0f1a174435b83f3126250342578729069609d483991df2836026c946419d833a26fa1d5c9ad02320eac4d78041066624c4012894b07d626241b08bc3283626fc4d383f70bba301a1d5c3ad07d62624b269640872b00944964391804a25421b3c02512cd0d5e4c5964d13890a3e2e28922848b29841e541198232091408c83ef1375046614781188543049c0214119804a046415082fb87e2590449642a1823224c401283f3129509d64c483eb129506c61f8894283031344a0f411984c604640c082d1045a28348074181a3be0b4480781af216500b635e81b511c206c401681811655098e012964712960fa44a4418593220fac4ac41198232029c044808d04c61e243618f3b25ae64f40e9818504ea593415089c3133a2704a1b85dd1146242cb2c832512e50a861508089011a021c17d89df00865004224945885f70bec4d383ef2886254a17dc089011a021ca1b85dd1142228c43c890b099611244d1965928820d844bb42a193de26bc17d83c107de256213ac089011a021c4df89eb13962774a0088a110f2132c1f784470892259c13a8a08830b0d9c13186c3327a06141dc878901120234a1b85dd1146242c150898907d642bc4a5941712dd0a86044808d286e228c48585dd07d25964a9b896a84c7046405382a106ae) (ReplayFast.packedGroup 6 0x67415b40218e820d3c1a3873d06961dec39f87290ee61de43a192470756008c10e8825056e008461594ad02aa3ba48a382f702520e5a1d5cdc10552382214dc01f04de0d3c1a3872d0e56094415b93450706008c6eb8d370536667c92392831cbd0a6e71f870725d239146d3831701c205f49de426f869609bc1a387270e5a1d0c395929502ba163cc5389f084df0a6c1a79247104a05740ef92470ef21dcc93b873f0e4e1cb439e87410e566084a1a858f337a59a496d935d0402629c57a8d8b1a52384c6bd826f27bd0c763a1873d157d0a6e00f872d2f21007e152831d05460d3c00f83ad0535007e00f83ab333a413200fc029003e1d043a1814702450eb6396872b333a035472f8165040e516a1d5d9bd31a10e8ec4e99ba872f2bd46fd439585966274422400f8b32003a1c8c5cb0d92029c256845509c109ce1398682801f1774007434581360284c7d8361251a510411681b311c104b61a28aa281bb0374174833882571cfc095812d0ca90e2e1389636870300ac433437b808230b4144876486f31ae44334377804a0a5a144c75f1a060a24349859719e10dd6012807886df0be414b80232d06230c03cc07907de4e4a1b3c21d1c110d5e0129734866f009455c408181024a5a092cab9024a0a4a17dc5d128190b961f781a88583009414cd6dd17150a3e39787332c020b44526822d216506e63059134830f0f242e9411d823a1afc3c494190552464208ec789238e1cbcbad86bf283209c48c888ff2a6e061c9978477264e219c14781b9023a0554ae2411d8f12471c399873111fe54dc2e0811c851f061c135c4130096622a100c08d040225d210fc01127cd07de3198be50d8d06761778154817f00945b180a518de032c0ad8c71002223d43d280230706267c1f5968318e602fcbb386f9183e59e418580eb09d607cc0ce40bf817e05145308c6c82b75e840654145814a31bc0a286cd18e50516065815b18e6032c1c180a518de267c0088c1f11ea0fdc3d2823707a20d840a2941b15cd0516b5a81f3028a5d94185833709d606760ce840882b75e8463840718d9a1a3c3148383002201c4b5a814524ba307c47a821f11961e9492695692eca13a407581f68197032c01298352a35032e0128c6b019631c4639826b18da0294637869517921d2c3b188ed22d62d8c1f98ae702b659e48f086cb12ca49ba0adcc6b019631c40528c6f07e62b9c639826b18da1a545e4874b0ec623d43d2815b0df21b2c4b28af282b7032c6388c6b014a31bc1f98bc918e609ac6368639033e315c4cf84eb0a32056c4fd86cb2df9056e20284070f02056c4de426b814a31bc34a8bc90e961d8c476916b11ea1e944cf97652d4259d40a284eb01d607cc202802502b65c7c5b140cb819631b4c008753004a5f64243968303db1d4c17285c11dda56b42c685532d36629c92b40cb98e6029463786cd18d61a3c32f8bc9133e00945b1835511a21d54ca494851daa1ddc02183f315ce022c22380cb08e6126c15682af0582654c161828f06de3dd2065c0a518de1b34635868f0c522f243a88edf25aa17642ee85430b1e319c7a385be814b02fc0658251014a09ac63540cb8196010c63981ed0bba319c2ec876d0b963a3496789d483db0d2cbee8c71019607b4c1a8c6b014a0104128899883db5f740128b6318e231cc0658a6912021eac1fb86cb31f22bca052c0cb014a0104bee8c70814b0294a9b8c70814b029492e8c6c8197203405fc0252f8902960128b6326b2215cb85407b83ca0c2c0e88801017d01e63cd8b4e80230bd40f687490046498c0088c9707de0bea008d7f103da1d140118767090e310c1ba83670b36498c03c8a5106ae1c6c38c80110ba20ddc03d92bf0196029454080a1070218e449d811f0a51032e0f68745090e310c81b921a80f7174424381ed0e8a057cb5795990196648c395877f0c2a01ec017829922b101ee2e8807b0f461faa1bbc6bd06ad00462438357139a004485a4375861e0d5a1b3c02324c60d9c01192632d9101e6011876724c601e429f4367804a2e221abc02324c60dea17dc023004a5e020cec80f033909b661a859b03d100563a091a104da29f42bb400d801a0052171c00d18910a3e00685e0850b00347c74283801a0a0a13ac00d2055098e006898484c30034834424f801a3f82123c00d24210916006930c8483003494c423f801a4dd20fec00d1fb107de00694e4817f003405f41b1801a22e20cec00d0f99064600691f8830b00348f8415b801a47ca0a9d99915f9052e2aa84812d3d04669138c9a822b154c24285f70b15044e01297c6818700cc96240bbadca2d4a05bc0252f9502d6b6d8b8e816718cc81286c52aa502c61308299059e558a037cc7f004a2e4a027c04f05c60ba46ed404f9b5a0b846d7400b85b60fc40618115023241b427884f5016a002c89290f709ca0b6c037804f1e5e0ba4841823f01564144012803b1eda042c0c48f96815707dc7dd404f8d3e0c9c35380f324b63e9c97f81fd20a23ff49918f6d0312013ca0f8025021615cc0a3406f85b64dfc86682e105ba3cbc8418051224e1aec0128a20801702c416d800b1be61aa46f0881705c236f406d8d4e801713d427880b501760b6c35486a5001605a405580b3315606340c493a300de1f12059c06d01b60ad2055c32b0cfe091c733400b8d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x10456840cf801a02641a18dfb0e5a1cf40678a5d1d2d035e39f873d0cfa323a067cdfb0e7e1cb4a0d819d15a102664e6800c80431dec3b999bd3351007e39f87410a6e0ccc582400d803e1ca43bc80211c120eac1578d37006e627400691871866142c2838e391c562c1c718400d8e52007c3bc800d004262749e083ab1c120abc69b80370546375c06b873d15fa39143568317028202641b3838304c207fc81780d91aa102660b48e09003e1dec39487270ee61de43958edd00ea38fc3d68121244a32a40c48d850b1e3e84b068d8e8043035c39e800d15fa007c39f87270e5a1cac688802101320a8c1579345333a461c18e90b302ba163cc5385f92c4a61246e486651c31026639e8afd0e5a033cbea8dfb1d2e026400086650cce382c6ff850b230d033e39e8afd0e521de406780d1230e382c3328add0001008601083430692035c393872d0e56039406a81652b66397cb1292d90775039639f873d003e035c39387410e561214cce858b2b320aac15282af23fa027440a40218e7a00343a18abe801b007c006802101ca035c39487410ef262749e08743066604245c18b0905a20fac617410980820044477873d0ef61ca43b987790e8604240d48d0f19ee21bc0668cbf177e33aa084c041002223d43d281611bae0cbcb5486ff062e07e402040e5803e00340108741065e1cfc39487790e5634146698d01043e23d43d280d719de033488e8ce5152e32da06bc7290ef20e8a010c7790e521cfc00f989d004606743a18138801b1ca400f8779313a4f0439f873d004200343498133004634448b082250d5a66b428180e51bb2000436c86d705520abc6d58d21006e042413a82411ba2035c070901b337a364a084c1df080e03549b68dc881cb007c33280e50211089639f801f0e821cf4688802333621ca43bc989d0ef61dcc37691fd0a0e03449f2954319ce33c4066837a82131d0c39f88971c1638ec15482af1b8634e41f9840a81cb1ca43a0801f0ef2627439f80ff18661ab480d8e4117da0894144400d80421ca400f8779313a4f0439f81090d5239140b08dd7062e19b471580e501fe406c24b849125d2077c71f8d371b4e003436786d71a11039671c86a91c8a0c5c39f87491c121d8c476826104c60eac334873f0e821d0c11982450d9a2e8466a971d055e151c2a48d3701ca08fa122c73f0e821d0c5d28cd9055e5c7469b85470a92039401b824484c72fec3668bf684c338e40fcc38303f107fe11993bb269107e670483ab055e571c69b9219006e1eb47914161854638220a0c5030a0a57dc715866d1bae45841cf8e088213007c39487790e4e1cac0a08edd17de1ab2010c729003e1de4c4e93c10d2204247228c330dda142c2838e3909ca38ac718842f02c2218443684a709823544178802082c35f2471541098d221d243948741003e1de4c4e93c1065e1dec3a181612e0223bc47a88bd0f4a07e408486cd297e26845c48ca70a1e111c1f984e305e22c3a084c7410e7a1a44704874303520fcc0848b0a83f31d043a199bb0086447492941618ef21ca436586ad0d221d243bd873f0ee61d040b084bd128a11240908e1f195210d496d41618d220584477821e82c31a4470487790e5262749e0816102130bc41778d51021237020b0c8bd0d2238243bc87290d961ab4c4e877b0ee61cf43a180211aa205840d483f316662bfc9318bbf09562c540668b1d138e3eb20b0d65b021300f434882af1a6e03649d6807280431ca43bc891e803f007c01080f70e521dcc3bc8347104a2ca480d86ac803f033c010801f06961cfc3a182af02c2042455c819db3760102084c01f00420abc0b082ab01a21cf457e834b0dde1cfc39e8db10002382403086651c1641b47018109050206746bc83871bf64d744ec8e0704c6365a0cec74107fe048a0b0c7270e5a623a010c01f0e4e1cb439e826f00422bf4057819d04a20adc9a281f91bae34dc01b816101a205946c283bb02e227646d341619a6e0d1c1a5872b209a13940b08e43053638aca2e866d0736391470b906d062a07cc13a8e3883f309bc00f873d00422bf4057819d04a20adc9a2834703f2348401b81ff04c2413414dc8e70a16491a130c7270e5a03440b283bb1aea27640b88d9283ff0d2c396872b1b9a66b48368dd101ca39946e78507209a4a0cc2241f984de007c39e802115fa02bc0ce8251056e4d141a783470696199c33281f902ca0e6c826816103fe00dc14d8e2d1c1e38a4836831503e60984712429b91ce667a0ffcd2d0a1634e20fcc73d00422bf43328667003e09bc1a780af033a094415b934507060d2c37787270e5a0eec14d81f91a72346483689970a1634c469a904d13b207fc68e8d1b19764084aa6429b9c5a265cafb41f9803e1cb4393826f0e7a008457e80af033a094415b934507760d3c1a586ef03f2361c83689970a1635fc6c189d91e7a35c43db8885197507e600f872d0e4e09bc39e802115fa02bc0ce8251056e4d141dd83470ee61de40b8829b0e1a36a40fc88e68537007c396872704de1cf40108afd015e067412882b7268a0eec1a7872b132e163a0cec34b0e4e1cb41d5819d268a0aa468f8dab0cce19946db8dc30a1641340b28d73077605c40fc8d90833b1cfc3a08743056e30aca5681228043007c39e826f0e521de414d83ab0042008c383821d0d5e) (q (ReplayFast.packedGroup 6 0x42432f80050e521c9c0ae8df71c2e1a24b9580e3061600ec1958073026603f43d68e4310be1b6ccbb8e3082bb042424d413383e604ca084c061004e001469b8df71b82385c71f8037091a0ad433a82953242369c4dc810880c301840138e431c2e07cc69b8dc1006e00146fb830b01c604cc715848d02120b0c0acd2eb1bc504ce27a8240824b001407180ed039a04846ae4109800a34dc6fb8dc11c2e390c72280e3006e0c2c0f984f9048103c63b795c881db001407180d91a85037600282b481af65e411a406189fe009c002806101a6387c69b8df71b82038c06b80fd0c26150425e80730f5e1eec42095c91aa240bc718842b089a1dec3b987791c7e159406dc1cd1951035e0028df71a6e009c6e080e300c2034c6d380730f6a209c15a80051bee385c210830b0e5a58a491780dd1bc60b6c6a8832322fe03cc04683e081a7034c69580451a3d02ae0e68d3c815309545b74061891a009c0028d371bee370470b8e2b01c600dc01d89b90c2626ac03984bd09b21ebc6a887bb2b9100ee69b8037000a37dc1858da703ca00ec2778e31334a48c46a8403b9a6e00146fb80e30481009e0788027053e1c9c3948059091a1a2407b87290ef22fcc35640278e7e1ca405480610156009cbc68132804f02a4055806100760424394978d0e7a0fdc39f872d0e86018c6888403004e506c09240ab815202ac07883c300c200ec39f873d0e86067457e80db00c6035c39e868f2da5036e39f873d01d9018614f80f0807703c414f8109015605a4078815d031a126c0cc84810b0a056409090b51c7a368c6e981e7000a37cc071803500c201d43d683090076539c6a780db1c5d0676394978c83330484699415d821202ac054815d023e372c6e4819920c615946e941998e521c9c0e8415d821202ac0cc815d1af5066608480ab02d202a4002819d1bd234a470680770f5a489490c819920c615947094199823e1ca4393865f0d0a48fc6ef8e1303320c9c81380fd04b238520e8c3bd0d09067608480ab02bb047c39487790936066427e80fd049227fc3574109815605a405480f1000a0a7c08480fd0326063424d8d171aba35646a984fd01c601dcaf087ad1ac2486412489ff1ade20746ad410981e21cf4054873f02120a7c831874300c602ac0b48251000a06740ae849b0b0a12040e88de91a5236646e48e131c1a35ec071807711b6157c0f1838913ea1eb41aa96d10026486441582570cc21c920e8c29f033201540b4813103a200bc6908d19046246fa0e8c00503a235dc6ca90c31b89074607180770f6620040e88d712bc2364a0aec0ab01e21c9c395858f0312057468b419d815603c4393872b033a345c0c481f90b1d06760ce81f9821202acbf284810b0a06649c1813100aa1cfc3948779216a2a6c357419d815603c4393872b0b1e06240aecd691ac635548438d6a821303c42438108815703c4394872701565e7c07880a90156067439e8741053e07e40118afd02ca3a84085815c83f34d14078419d8e7e1cf408482b28303199c57e41659aca199c6ac415d80461ca4393872d0e7a0a7c34483bb15fa66b42809342815702ac05480f1000a1cfc39e87411a6637cc70d80e300724fc43d787bb02ba35a414f8ea1022e374c08582db1b0202446a7821d039a0e0c46d8da282bb1cfc39e8487056502ae05480f1093613f404c80ab02ba05860908d1682bb00143bd873f0e4e1cb439e87410ef20a7c75081170216043468c841f02e634740e682ff13fe0eec10e40ab8132001439f874102ea02ac14f8ea1022e042c16d8d771aea0c240ae40ab813205f40bd81751ac6354c6aa829f01fa090c6ac81610e7e1cb439e87410e86121c04e806320c62bf42978665197235bc1f5844901560f7c6234161890e2fb20aec15d10461ec403b93f102ea35f20aec0e30e4e1cb439e833d0de6087401183bb015e05d40be8d871dea35c2054c0f1000a1dec39f87730e821de424d84971a6e37dc71f803901c6055c654829f1bae0c249f787ad0f5e1ed43dd882702ba3a8408b810b05b6361419c81750151057691280051bee06246c2829f1bae064c6d388db0706038c0b495e11c2e3e846c781c724be354498c8de282af048471f414187de02fa084c7290e4e5e7a07bc73f0e8210d4267847081e303dc002873f0ef21d0c6938dfd021208f47049743091a37fc07886631c160504cd286a905fd050669380051bce038c39487791c021acc1798d45027300cc73240f19bfa12346ff80051bce038c3bd873f0ee61d043bc874301e2675421a8e01189665dc16b88692de21edc0b4807681e300146f380e31bfa133c07895051c01042600282b881ff0c247bf93ee81ef03dc002877b0e7e1dcc3a087790e86379c6938e0b061a00e415c8e09047a1bcc9f8994f0f5a0b6c42f965714fa67646a282d71bfe0b8427e8ddd1c0a0c8c2b2817b1cd62a2207bc913000a0ae4195867f186503c66fe84d91a89034e01c80371b69033e023818081331cf40578023268900f6394877906d90036af08d60800b003411d80992812003432f8729019e00141a880f701e2121cbc682a3053a380c6938d451b6237fc01e8392800b1ca439380d30009033ea0487290e4e03fc0ab988106a1026604c800d019e04241018207090e57da084c3430831033e067800d0e520a8cbc640e59d2e) (ReplayFast.packedGroup 6 0x140c481931be635dc9018d9480f700146ae81211be501de03187af0f76001403b8d5d02f637ca03bc169000a1cfc3a087432de201dc6a1803326ee024c6f584bd25b501de0b487410e860014bde81cd021636540b88d7680c7001439f87410e86188c6f5934920be01cc9478daf1a8600d40b48d5d1bce045cb7880a725b5013e01d8027000a34c46e88df11b76158414395e4807700ec01380050e7e1cf43a180771be238e40318099009e01ec12a8d07066a323a03dc005004e01ec2b0803b0e7e1cf403b8e390152013c9a487b5104e0a7c6f887410ef21d0c078830305fa458466683c3027e38446b3922f039a3682054c0271c0601de002807b00761dec39687730ef2034c076807705b602a48b0917f070633341e1839f07c203dc6fb8dc11c2e361417481ef1aa2071c0e18ca906fa0d3207bc0050e7e1cf43a08743013204fc13d80f71aee35740b881c11b2903de39f873d0e861bdc6838c99300a36cc6ab842103823642054c0050e7e1cf43a180f300c602640548daf0dee5b4a054c09907e202a2079c0051bee370416e8de280ef03b40698005004e01ec2b0803b0e7e1cf43a087790e8601dc8b08ccd07860e7c0798063013203c409f827b0606042437b80f71932355c6d98421039a3642084c0051aba35dc0e681711b2903de79e87b5104e1bdc06b40f3800a009c2b0805d1bee370470b8d85006e0c2c0f781fd1c8a1aa471884e7048101de002803b0ef2034c17e80f100ee01ea078c73f0e7a02648e54077800a1ca43bc8df71b8201dc722832b029903b606980050575035e1f7834081531cfc39e87430152323a069c03b000a0a7c6f3829f1c12026437b87430e7a2aea03dc07b053e349a03dc03b1a6e026439e873f000a34940138d310dee341c50b874300c603ac3bc82bb1a3e0564c02825506060bf4cd291611a5e33341cf84e71a52346418581ef030901de01b86f5061a0b9cca740618ee61d0c020845f0d81014e45787b700ee05a410e404f9b760a7c701403baf2a009e029849b090e009c002803b00a6013c6928159056a1cfc39e80991a0e1bcc0998d38809f00ec0298027000a1cfc39e8743009e36bc6f58645056a018403180992da90186243849a809f009c00282b500a6126c243802700a6034c071803b00e61ed4413873f0e7a1d0c031804f07de401a027c03b01321cf439f806100a6009c00287410e5601ec027832322c2266415e809c809f1cf439f8d07000a1ca43a087790e860bf45989805009e36d414684d10d650266394877900462bac8f2407b8076009c39e809900f604cc6e140998d1e09e203dc03b0e7a1cfc3a1806307d600ec01380050e7a1cfc15d806100a6034c07180730f5a493c24d84fd0e5a1d0411a807b06464584011839913320e7c623809d01320f8429d817502fa440c6b8407b82663792030c02700a6034c071803b00e61ed444a88271b7a386c322807b1c5e018407680f10de6390435480d681e31cfc39e8d07108e008c8b08de081db197cc9086970de6390203dc0271b7a00ec0298e1b0c8a034c07180730f5e210424d84fd000a564c2158d4f089e03cc25e854100f60ad419180d7a5d6378203dc02101a9014e03080d700a603b403d8e2e81db669426780f680f7014c69980051be6009c6de803727de1eb442f848d1c4e018401d842f1fa651ec32f81331c81014e24680050212014c03d815d01c204946ca407b804e03b4246873f0e8203c498380530212018406b80e300f600dc9f78e650f662004ce380f30e821d0cc6481cd02d2367497897af1c1e2aa4714407b81c603cc02e848d01ae1d043a18db709de399401a8d57319207340b48d9100ee01ec3d98db310022aa4bd78dbe81db014c0848027091a03b40ae813901da00dc9f787af0f7639944098d4882bb009c002815c81e3014c0848027091a001425e84d901da03c40aecded1b5e00dc73240f181da03c409ccdb7027234f2078c03727de1eb43d788530f7657246a484ef085e129a029c109004e001402984bd099e13646dc8def01e2352a029c109004e00ec246806101ae001439f874102ba03cccd280531c4636e46f78471006e4fbc21387ad0f66217c400947b1c6614042a080d50bfa271c0ef92cb1b3d0576084802700c2035c076800501ee36e46f78d4b269249c440940f78ef61cfc3a0843501ed042603080d70ef61cfc3a081091a5e10d4cd284cf01ef03dc96d92591ea6077206bc32b01ad04260ae80051a4a04243bd8773033203cc92d854101aa0b6c2fe89c71a3a187c5bc82071a5106662468d2d004e347c0028d251a2a204ccc187bc82bb1234696842f09de009c68f80051a4a12f426c8d152b9220243dc41599a3e1914695404f800a013c6a18d3d05ba3502099c32b1865035e394877906461aba030c02701b900ee394877900c238fc69b803b004e035c0028df71b82038c01b80730f5a1ebc91292190f7657946eb8159065237040028df7026603cc4098d5082674ed44ff8f911b0a0b1c7d08d8e81af009c099848d01a634dc0028df701c601cc3d788050f5a493c32f803b1b8200146fb8ccd056a45847648de304620b7406b41339a6e009c002877b0ee61de46fb8dc1093638ac0718037024239946548e3100ae03da084c7290ef2018627d85010d5900ee0138dc11a6e0424715803700c2))) (q (ReplayFast.packedGroup 6 0x1dcc387853d001200d448195e11ae200ee0fd8824806b0b6c0018531000a0ad48938d4705c205546ef4031800600143bc87730e1e14f400486ef1c3637cc6c093f101c61ed44cb88271c26240c6d189b920ee0cac0b495e11ba5009e2c2800880174f0c68b40098e561c9c2c587270e56163c00180050ef21dcc006870f091a14e429e800900621bbc988800b1bea387470a93f10f6a209c481803b1b49002e00186ef001a00c4004853d0a7200143bc87730e1e00d4005803b1b31002e00186ef001a00c4004853d0a7200143bc87730e1e00d40a481f3007a00e40138df301c60c2cca7800b0481009e001800d0a7214f400480270076369a013c031000600143bc8773001a1c3c29885390a7a0024013803b1b29009e01c81f302921bbc071830b27e209043da88950dc6013c0908026809f1cfc39e874106fe4b042ef833b0d3500f62468d9b007706349e94035891a001407080351bd6386c0be9311251e3834cba87b4806b00148438df327e24c443da99751c250026018800d00061bbc00287730ef200cc6f380351b2e14f4702803b091a37f438780090f6a4c4441389031bf500ee393872b0b1500d6001800d006603f439487730a5a5d6c97f40338e4e1cac2c740318e4e1cac2c7800d006234cc0028d2500061cf43a087790e86048468b810b2f7a52b468a83031a3e0ba429c8b0c8063349c0c481611a65009e0138193031235c2013cd55031a354a006c003000a231a001c7270e5600cc0018035031a163c013803b00f6000c019803503260634018804f078605a400680050ac205a494787ad244a05a43bd87290ef21cac0fd803d0bf6650c1d081212c1a36047d08d8c809f000c013877308bd003600285611ab20cc46a9935d001900d6002803b056a00d40198003004e2a941e1803100c600ec128805508461cfc394873d0e86013c6478b6f17aa5b4441888c12cb65e3457e404f8e8202fc39f8743008232445138b690e8e20b201ac0330006009c55283c302d200c403d806300761cfc3a08743006a0154027804100b232445138b69179e0d54b17997b2a0501662118054809f01540028561063a0b6c211804e80ab276c6d0404fa51e1ed4413833901720c243108d92800700c4002802700f61584031803b009e000c01a80730f6a209c3a180550dee369c6eb8177061202541f9842304fd015639f87290e7a38e4bc682b28007013c0198031000a009c03d856100c600ec3bd873f0e821d0c03b80031b42359ca5681173196042c08682f31afe31740b881e880071dec39f87730e821de43a186f70dea369c6548dd71c8a52b408b98cb02160bcc04d8d851bc6572c0b880031c2e265c721404f806601ec031803b004e1cf402a8dd1009e359c02e81cd1b764c146a6404f809e009c02a873f0e7a0acc71c404f804e00ec02a8dd1006601ec031865f009e017402c8d6680bb00142b0873f0e82045c0e682db0186353202ac03b0e525e3402a40598e7a00d40a880fe80ab018c01886f50dee00cc002802700f6158401d877b0ee61de46eb8e4500aa1eb482f80731aa200d406d40558612017402a8e4309d60a0c8dc81b11c2e363c0f8960b1b09015690c850d268a0e0c9668edb1bc500ce002803b057100c6002803b0572018c013803b00f60154018873d0e8606a439f874100664d141c1806900b2326405f8c8d14e6008c008812703c1016639e874305c900ce39e874303520014013807b0ac2018c01d805500620c240b4928f33721ed2018c0050ac237446c98059007200cc0188dcb1a7e05a4cd2928f1ba6373c3db860509ce4ea202cc0730f6a1edc4138885120632ec6e48dd500b20f0c9ae8dd9061a13b48279433041e090202cc743268a0e6c6ba8171143900c639f87410e8600c401a8039006600dc6ac8dcb1a7e36ac0a381c7022e467498340558e7a1d0c0d48005004e01ec2b0806300aa02a402c80730f6a209c06b4059806a00cc01b80ab1aad015602a803b0e7e1d0404b8dd700b20b6c05e9345022e008c4eb8d58817b00ec02a81931ab204846e9405980aa00ec04b8dd7004e3744002807b0ac2018c39f874101a605a40c9928f1ab2127c24e87b7006a01642198885329e11c405e935a81a74d1401189d71ab2073469f80c380664af204bc055000a009c03d856100c60c24054833d10461ec4926928f1d0605a404b40a98e7a1d0c1f981a880ab0014013807b0ac2018c01d82b100020c2402a81691d324a3a02ac73d0e8606a43bd87730ef2015416b803507e64b1202ac73f0e821d0c02a81471856073416d80c31a89025e1c1934480f701ec013849e81270eec9a2407b804e34c4031807b0dee34da03dc06300ee016403d8d15012600ec6908309004e34c4075873f0e820cf441087bb012e096c05484bd09824c1c80c8d2e815300143bc807b004e34c403180eb00ee345402c809300763484184833d10421eec4148885012e0bfcc87923709ce34e43548d2e812f1d0c39f874125fa12f404b40938e7e0b6c1708a9b1a4501ee69b807b004e34c4cd28d2f09ce01dc031803b1a420c24075873f0e821bdcc87833d097a208ccea923b086634b4333997680f701dc02c80630e7e0b6c54d82df1a4501de01d80dc80c7009c0028df11a4a158403187b3100201dc03d8de701261cf40578743000a379c3608df68127) (q (ReplayFast.packedGroup 6 0x1de439486250bda073427185930d5900666fb86f51c71004e001800d00160004002877b0ee61de409081231ade358c19882ad054e355c6ac910b195100360018001091e5cac005877b0e4e1dcc39e87410ef21cac04280098b2204841ff8d6f1aca32a45f680088017000400287730ef21c3c005800100061cfc39487270e7a1d0471f808507fe38146b482a70d0a0aca005c001000a1dcc3bc870f0e4e1cac2c880330016368c0fd800301ea1cf471f806d0e7e123c284849101aa00348318085056609ec7028183055a1fa43f680130fc2544a006c0010e521c9cc77400b800239040028df31c7e1bcc6c0805f061a000c07381e30016123c2488e1b1c6a13b412784c505c6353a005ce3f000a37cc0008e410e7a389cb9584f70cc640cc57e80991ba500263318afc8003000c00082ad0016048471f80090002000c00c801f054e003200fc121001500660058009000612442478121002700143b987790e2e1cfc39e8df3002636f2005c0090002000c002873f0ee61cf43bc800b054e37cc6de8e3f001a12442478717002738d470d86f70c8a341a006cdd31c7e1ca4393873d1c4e1a240c0400b8016003400187430e82020c00082a732be042c01496f100921c9c3968239132e024a006c779000a004c181800b00120004001877b0e7e1ca43b9873d0e8232a40068b0d054e4cdcbc691ca80271cf4004800b015e000400180050e7e1ca43a08779054e006401f801f0042004c6ab8d5d0c8a069c99b8d072f1a1bdc1618edd1ace0bf406740138006011c39387410e865bc40e6995f07fe00a400982388043000c3bd87730e821de465481cd07fe369c0b98d848033000c3bd87270ee61d043bc8743003232a4caf83ff05d5007e00187411ac607341ff8d9b02e635f200cc00300020a9c00480050ef61cfc39487270ee61cf43a087790926123c38b8689013a2bf431281cd02c900360028d571aba0ba4003400980020064004802100120004001800d055a065c00287270ef21cac00f99bd0b160c0c17e850b064e2742010c0030e4e1cac0138e7880130004001800d032e03d436585d903f600843d580092cf1008600287790002000c00682ad01ea07ec89b82fd032e1d043a180210d8203cc518859b161d00860008019800600340cb87430d8238fa006c00d02ae00040018023010a4d12006c001000600340c781952cd10036006800300021dec3b987410ef2004c9a2802307fe32a2009c00100061c9c396841721724d12006c001001a1d0400187270e56002c00c83ff0b1d003608f800d0e82000436580050e7e1d0c0188013004237cc6d18e3d1c6a03ac0f384eb2cce010c02d812704361fec40188850a3a11244f68cf5050a45ba018c0030e4e1cac013c4910b1500863a085651c6e010a00cc77b0ee61de43a186c11951004e00980190242358a00cc0030e4e1cac247858a8027001439f87730ef237cc71a96670e2e38fc37b802300c233c2006c77b0ee6187a000c001000602147028e090006001439f87270e7a1d043a1872b0246657c085859125f61244463809c8017021400140019c1200146f380011c061bdc7c580030ef61c9c39687730e7a1de431292011c0a186c07a9137132e09646fd812906560ecc90580850013448c5f6400180061ca4393873d092238247028dff00120004344866715fa02145f64009865600844b440038016002400180050ee61de4463971b09fe00ec387400b8006002c3948727001a1a2437780050e7a1de40098d291bd2383c6e493370572385c3338afd0046010402986968027000c00480050ee61de438b870f0a7a004c2fc88248027000c3bc8005266e1dcc387872d00320f8400680091fb6004a00cc0090032000c39487732c1a14e47d799ba803300640048003000a1dcc3bc87170e1e14f4193808c80331ca43bc86b2801b000c006853d001213fc00580050e4e1dcc3bc872b0b22081406a832b0e1d004e39f873d01c9002e00280131a4a002428480030dde1c9c39687730e7a1d043bc87170e1e4cdc29e8027007634cc68c8d29003234841dd8387075205a415c89571046240c68e81fb1f76064c0058d228033004c69b80090a12000c00287730ef21c5c29e870f0076009c018873f0e4e1cb439e832b252a444400c8d1d22ee398c1da802302b2323a018c003000a123446340138012142400186ef000a1dcc3bc8027001a14f4246870f006200ec0098e0d1bd635f407181752bc24a3c6e587b50656209c88889031b35004e013800d091a00c400280351aee05d40048509000614f43bc87730e1e00ec6f4803900ea1eb49129219007a37149ee801307cd00f60068005004e35dc00187790ee61c3c29e800906564a548888201003236546c4917707064ac201ac03900121424001800d0a7a00143bc87730e1e00ec071803500e500ee1969272806b1ed441387ad244a038c013800d091a00c401a803b061600f40ba8d7a8077000c377803b067900f600180050ef21dcc006870f065614f4013800906160c1c6bd8ddf22ee08041c1921d1b1500ee00180050ef21dcc387832b0a7a002428482db01aa0024001872d314e0c8201ac827000600143bc87730e1e14f400486ef006a3724481803b1b2500d63968727077600e400186ef258a00d40b48175268a35e201ac82700061bbc07180050ef2) (ReplayFast.packedGroup 6 0x8c0f480570e4201d6093814080af067c00888ef0046010c9c8803507d622f403a874703d223d43d2825112563c4c16780572d960064051807e80af010c1a58057186101fe1c882cf17e200ba03ac035033e0044477804307d607a49c885d7111230d413681272a12006405183910962324c1678a24806b067c021803525461c7201ac043014e01642eb819f153e009400888ef0ebe01d415f880d025a630c01a808917e200642fa8a8d00fe4a4c052408986963c4c4388059107a42d203ac043033e2a7c00888f50f4a23bc45e802300af1bbc0218059014e175c3af878f00ea09447898f4b037e0cbcb5486ff0d96143c19f96092a56271c0ee81d900ae031203ac0a70bae1b24324864f0c4e111c1ca92b31e96138404489c70a6a09a44b081ad03b101ceab5801880d71d7c1d34043804a2b043a380750ba202e43b180b711de067c44488bd00ea174405c806b2a3601cc02197230c721d64243973b058a5bf4aab859b023e1bac4e380952cd2283c7c991cc80e701d42e880b900d6546c4378072816f01d42e88ac1076e5de40389223052501d60358ac12a3627c40208333156e008c0088361118625e400c891d156101ae01289f100ea01ac00c40759582175403a80b924c6175403a80b913e223bc45e80b7088e193cac88251052654440a18fc5052228aa05cc695076e5de205bc95d00eb27c40208ab7004600441b0968f0bba23bc1fb96a3117a0f842a1871f0eba06cc3238075088e050c2bb402d836a00b401740b5ac6e02a413540ab974a016c1fe96928153021c00f401b836e3a7cb27801b05aa271a04ec76324c62c62039d72307de5f0a021c363052500cea8f80250ebe08a401985d700e61e3c2988bff31ba3ae2019c03304520104021873700cf2ae414b8bc30075010e0198229008208840218ab9052e2f0c1d2803b0bf61ccc0334043806608a40208ab9045a0a5a019d1cf044e0efc021809d0b2e5a0c8e780bf077e00cc1b0801102be1d7431697cd022a150c2ec80192d466022021c0a9015608a48e78043077e016c0af81030032151405a85d92f9902d61b080112d465cba055c229077e089c01982f881530efc11482f8813b089c01183bf0416566c2ec815f0eba5f3459a80190bba00cc50a4099aae6006204bca0d0749024e92a81bb2882164c39c8be2811b029c16888fd23be1c7451182690686282c532408b8b32049c60b400180020bea03dc001281901de000851680eb000448a407380024cb2037c001279501a60008f5a80c7000475f406180021c0202ec001223d016600090f280ab00040874053800256da027c00123d5011e000877e807f000439d403980021cd42354033a51a2e8a015d26311f21d8a014c5c90031009e3a3874b17ad00768ed8e948033009cbd080272fba007463d802918ee01bc4d28bcb0e9e02dc16d80390d92029c0158c790d9a1a3c04584472566006428788dd07ee100c60691df230e63e2015c487004e00ac00e8755006500e6013801d005631d405b831902b65f7463d802918ee01bc3aa8c590a2a11242548c79090e00ce01297d916ca07b4b72402b804e659405b401d804a00e41f78b3f00662e2c013847700de2df43a783fd0eaa3b54a4288d1012a016c3ba8777042a1664ba7886713e6007401585570bb2163c11c916c80670094019403d8d7a0b44c7d8345150e0c02019c3ef00662cfc01cd7a1004d00ce01283ef156a0fbc01296ef07de00cc0128b8f004e01bc1fe874f070600e45b9996505a2016c28a803b0e6e50741d286cb09425b0437e8905065e21d4422808f099100ee16886bd07be4b94593832d04b900e60198383014e00e439b86c914d608b4a0e83950dd900e6053838314ca0d0c8ef40338002009c089878921e61b0c9e6806f07de0094133892906962df45b9850f0d961124b60890507d221d45a984cd011e477a018c34511f9009e013803900620b6c00f9716806300e401896dd306a00ea018c031007600e4019803d004a59345a9403d97161ad461b4031807600e41f59835006100ee01c8027003e2c4201cc001025e00cc013895f008100ce0008033025e009c35b9455003e00e419997168073044c5744033863200ca01ac0a7019100ce0138033006a4a8c01280ba806b00940199835025e00444778023006a00e45a98c1d10de30a201cc40f004d00d6013840f186d00ce1f580252dc100c60128b8a804f009405a812f006200cc037926311de009c1f9803515d200e40cf8c5910de0c6405f4039804e0fcc01a8ae90e3a5b8a01ac3ef004f00c4097806f24c623b48b58033004a2d941ab8035167e608c1f495c30d96009c5a9403586ae00945b2871d2ddd00ce01482c0806304bc01480250d2a0a62014c025306a5cdcc1a8112804f25945c640218c6658dc3628211204a097c1b2401f8c66061a00cc5250b69004e36586cd02a5003604788fc801711248ee856a801300945d24005834a23f2001c6931e11000639587790e821cf43b987270ef6000c000800b010a0014248972b0011001600087292dfa000c00080050ee61de43898085001a002c39f873d002637e47108e3b1c8a382c37b8bed055a341c3228dc280271d040018001000a1dcc3bc8713010a002c39f873d00260b6404e801880271c9c3a0800300260ffc395858f001a12543bd80010ee6)))) (q (q (ReplayFast.packedGroup 6 0x4591405d80022aea02bc0012f0d014e000864a80970004c21404380022afa020c001190d00fe0008ca4807b0004631403b80022dba01cc001169100d60008b86805b000434c402780022f52011c00117d100860008c9c803b0004671401b80022ec2008c3db2de5000ec1780188003000c18c8001004a2ae44d88003803660d40088003000248e400e800300025b5a00ec01b004a00040018747004e2f0c00c96cb2495004600d983500060fbc1f5801b004a00046088bc3003e0214008808d00ce1cdc11683a51276554c21d849a8023000400183ef00360fac608801f1786006464886bd00220094bff92a31902289c03380350039007e207871c8037008400f80230b2e58dc138825f0036000c3af902508b20fcc7378ec71619008e011874b00061d9400f963704a220b408f802d11de2224b1b8271204a111cafa80191dce1f6a016d0fb003d008e00f895503790086b8680028037007c306802513e2006c01190250d0e43ec010401b803e183401289f100060fbc1f9838b0072498c476916b005a298c1fb84152b7664b436585d92ed250ec00d8b27016500e6b998002802302fc1f780038022000c0129835158100b635c83808023009400198352a36000c00890fb004a60d435c89f1204a219c4aa802c80431ae4c1a8023204a219c010802d83660da43d494788023000c012801101d2016c01c8019005a1764c178378805b0094074805b00720064c1a96b5052658dc87d863104be00b201cc7470b2e476c476916b0da623dc45b88ef113a222400085dd21ea5a64afa964307a900b60129723004a016c2cb91db11ee22dcb2185d9122d009e000837680070004012829700220094000800901d22da455c871d011a2f0c01d8b4303360d4c39b83fd0b26507400186cb173e20ec13e9638802300442e8878d00a60004008860d066d0046012805b000200e40088b8100122d5c2cb91db11da45ac00f8001004a2da45e1840f003202ac5a1401f804a000455c4011b06a009c00888ed22d600f43a396370d7e5d3cc1a90fb003e021c016403db06a00940548b5e8073009400083e916d260d41f68aae806b1cdc06640338d761a0410c8a62806300fc11683a531220e94168805c805b622c02583f7238a106c3c2402b9d6e0062013c6331dc202d2000c001004e00d40808042804f00ac0218035004e00040208adf0d7a3f1418882cf0bde332485982fc8057010c0008a9f15c1009e021825b04d23f14000c035008600c4020880d0002009c34a803d00d5009e01380010062010c01a802b18ca498c477889d005a000403c402b800200c40218035073a009c0188043006a498c477889d005600b65e1819b00321284a0081a3012500ae0008035018d009e000803100860104406803501962f646518ca730461b343658ca112ca0e12000c03100860104406803500021ad45e1803b0e6e50743658027019600b401588f511da1e948b5925307de5aa45c4841d22c900b601880270196010c020880d04c9009e01a803100860104000819b101a1af45e1803b0e6e08b4aa9893b0e66006425085930d6a17443af84490a8a54fc013869500d63014b65802d11de1d9424d808509121e7a016c4490ebe21d444484cb0ad62874047811f00ed009e018804300022f0c00c85450892066c25086b505b6250404e88ef10ea227443793990996131c2d980df236500060188041000200b4224953f007225041f583e9004e1d8c4779399023e0094580809514a208a401992168073010c020880d07d601aa016c00100620fa406540018062000406583ef004a2d42000c0310086010402b894103d200e400092630ec61d2c5e24001827a000411481ab0142023c2e881d70412112440688ef10ea07d4266835d06be143c016867930a9015e01880430082203434a806b07de305201cc03100860104224953f101a174450a90dd16021d1c34a8763128223bc0f493990452047c0eb8a5100674024b3440318086190c011801111de22f402b8039107e25041288031006607a201cc057007201c403cc03506e901c602186bd002223bc44e836131f60b44a2083f70346307c36586b1094250045e180188073010c01c8057002223bc44e8035184e0d84a2081a31786025cbd58018807b0fbc630403980720fa402b8023006a190c6328941006629da01cc0570046190c01c8941006603e201cc03d006a0fa41e8804318c201c462f80790eb618e41ac8273007e02c401c4057846e0d84021801111de227445e8023288200c45e181a3012e094400c84a12ca6192201ec025007a2034021403d8046004447788bd008623b48b580350c860dbc01e864306de0f4403f83ef017e015c632407f802223bc0118b8903aa2dea02bc01111de008c43781d4806b015c0cf801111de008c02186c90ebe175c053803500fe094403b85312566111c129407f8bae029c364821700ed00d60218035033e0044477805700461d7c08f813102761c84128892b00b201fc3c780a70d9214bc8cc932b0d5247ea03fc05904a2029c29898f723f64caa02bc035033e004447780230086015c1b0807f023e1c84128821280ff0d849c885d7014e0044477889d0d92503c0ed9461034606bc00c807f01f605040b1822f2802149cc12407f835e06cc05386c92a4e0c6c0834057a72200d40cf801111de) (q (ReplayFast.packedGroup 6 0x844558066809b00441f5800b22d61d3c1f780bf06d6321455b814f306a0234b988c5b089215b4ac68c83111e259441a86cb2da21e1412883f70041002e00883ef017e05a41b583830b3201c4031877700165b4417c8251156e003600882d12c0223f401080872f7a451cbea400b802202fc1b588311066230443c888d156e0174c1a9731011a066c62d84a10892002c2658251001900660298483003100a610a884f285d00060268001007a1b340448025007a00043658028809b000436686cb007a00945e9802980ee2b12000c02500520004366806516d900a636586cd004a0e0c01480770d7a4814c7c82d1283a021c39b88e114ca0c7c026402980ca5de2000c3ef07e61b3436580cb07de00a433283f300021b3436580cf107224143a68355071e05241b5838323aa176402980cd0a86163a066c74d019a2802067c3ef005219941f9800106d60e0c36686cb117a2844066c25100ca2bc406390dc80530fbc000862906aa0dac366874d019a0e3441c88e90a8601940388c85049a00a486e40cd87e61b3436580cb80ca0fdc57898f9023100061f980008193177404c40c7ac0263e4a0e82d12faa1cdc52640018d9a1b2c1f78001191a01dc5764001800260d457840c580222f7c06293073192018c3bb8bf4818b118c22a85d700b22fd402b8238804f1664013403f822e00fa061c2a7007d015e02b803e81830abc01f40bd854600fa05dc2a9007d02e6156803e816b151430488b3111222742b494c7023e068cbb740b3809e051c31c805480bb017417c40ab809e018402e804b307e00f4055808180ba1ddc04040af83462c94047404b809600fa055c4870109027e5a38b6d07fa2eba04ec5151811025e04b8b60802760fc00940978a2a2db2045cbe7024e2d12044c3ef0209021602985910b1a004c01d4081a41245b203fd36d27a1010e02190c716e1000608e800080f7052c000407792520002039d965000101c6a42800080d760040004065afba0002031c8d1000101868e3800080bb1e2c00040578ed20002029c7550001013e3a9800080970f3400040178002068c1fb85fd08262c9c59e808f0bba005cc728905113a1d542c785430b5d010e59b9670808302fc1fe8b3c807f6524000403daf420002018c50b0dd900be18b8190805b12848eb402b807600a62ec85dd002b019c00a40278542016a011c6652abe599401640218d7a0b4447e98f92c020f8c12580610349007e01480a88003012c0008084803b112443b88d2803700ac049802914260294015809f0161005e10380aa8007000c054807f005d005604780188023009400883190085004600881a0802707ec05540118eaa5f64bee8319004a11dc3aa82f50a96234413b8c530eea1ddc2428015277e49a4247813702ce53e402782b5230e4eda002c7350e6e248405440038112028c0544001800606bc0d980010022007c35e97d5260202ca000c00105a20f7cad0873915c10006a0d800306c2023c0d18001113e241c04b98f909421b2ca00801d017e5b040114001917e20bc009964d06b6006c1a98003035e17444068001000a09441b8811f00ae0174093965b00ee01c4114820901dd001635e80048007000c16883e2800749541928013002e08ac0019479164e1cdc1eb82490181005e0098003002e10344b4861c802f004c2e88e7d0006005ca3c90b10e6640e2001c003002603441118203233a12d403281ba802f1ce4a2040038026174400b802103b2076c1149255000601cca5688fc8043004c2e880a124aa000c00c80890599005e2e8835b2c5a1e6409a83e5059a0b2404480a90032027410389c730620352009c01300ce023c168807b07c600f43c740138026005c168944107c60d6c01e805c802f1bbc018801305a206eca2083e30e6e0d84116941d00ca0cb49ae843b2c0a5702009c0b5015e009400d8017004217740d18013124a63e425086cb286e228c1f7890b0f061d3c01340138026005c0d780412faa062a00bc025002e00fc01080131146242c1b085dd035e006c020805d07de17540e481c50a2a5a8405f808b00e201dc0778081283501063c7807a807f068c01094370942025a00bc3190026068c010801700631e3c031401786c2177401f94c71146242c035875b0c7200c2009c1a30042004c02085dd007a215c49298f931f601c425086cb002e5aeca1b401380a60fbc00940b7807602c400c40b5804a006a059c04d12b50086010802507de006a058c09301360352057c3ef008102ae2d385fa803316fc00c40a98b860062052c4b10031028e25c8018813b12cc00c409b8bee0062049c5f90031023e0db80188113156400c407f8ab60062033c5cb003100ee2a980188073047c0b640358d9a238a00dc06700270b4400981a9007a2494c7c83e30a0e06bc4ea88250136541a009c013175200d2009c03b0036241435e82d100265b0400f8038806b2f0c00c86ef113a0c6401a9401034602340494053807a5052025c025008500f618c82d10d865c2401292a305a220341fb81f700fe445c03880010c5209443a6805307de00f40a284490c9a22ec5e1916b00961e1a029c62900a6016c32688bb178645ac89a8018810f0da42d64085804a019a03fc01b07de008203cca5911c100060008312802700040094077800202ba038c00115f901ae00083f480cf) (ReplayFast.packedGroup 5 0xd2400a82cf05e2001c02d832f0086104c00c8bb9042a2db401a8b708033411c80b86650cce4124018903c800f016c0218413041602ac76c8bdf307e440c33b81df000e073c00c80c5016e127c28781b92cf900660558f38800f3d3472b8f671ea22fd40038f651ed208cc03380d90bb619940174015800a009402d80bb001a0d0c35e81690602028400a80ab2cc6070c0e6807927810056008800d0d7a02ec18080a1017a030401e8025000a003c021841302d200540a3810b06e5005601e8025000a003c0218413001a60d416d8f671e8a3d447ab8215136a235a007c011001a1af4012803d02d20b440078343017a02ec532894f11fa031c147873706d208b41d293c12f7a4dec0558a550131003e0068073001a580405c91df00a20b4404390b5039610d421d93f4801b29d40128011001a2ae4a8d803d000a003c34780151582016c0108019158900860b4805b0b322dac0298063090e1ddc31e801f0e6a1ce401d806f182e143cb7d401f98a645b497d40198e9e05a42cc821507fa2d7401689f2802b01ac149400f80e20034002816900b6166456089f1002a22cc00781eb00565f8200ac9f111125ceca849723011e00ec052801e801f237c0088aaf13e23dc4be796f1007e422417382ed0dfe43f401e8f35012e5024bea811a801b009402980630eea5d3c4f886330255001601e800d000a0dac0398ac4801b0fbc00680050032008401e8bd3007a05a41f58bb3002a004405f8599001e305c28a8bc6804300141b5801d807a2b1200cc3ef000a00f45e6400d87de001401e8bd6800b00441f780bf000a01c4644859902d20dac1c180630eee0fac60c9733002a542444788352da2094400640158016023c92a400580220fbc05f838306d605a400287e71056221c45896d104a2014c03880150b32018417c8ab70eee003200ac01107de02fcb68836b070654242b4958d0a92151c223804500e209440b4806300161ddc04d80930032005486e800d2ef100663ba82f9156e42ccca9830305aa4ca200ac5d90c0e1824287851b0a260834bf5849f00da0304061808302fe344c058805f05860c148478246801700ec0318777003100160388011001645ac1f780bf06d605a41f9804d00a60084bbc89f1006600ec0478067002a60f400280a900aa196425080a5157200745724033802202fc60b98e50a1e14541fb803315c9008600883ef017e01341f5800b22d61d3c1c1836b02d2008486e805d001e027460b405d8076019c00c85d92d421e0c40f8c12805b00ec03385d9003100861f7804d001645ac0b48011017e0dac1688087004209a485a81cb005a028a010c383001a))) (q (q (ReplayFast.packedGroup 4 0x60b4811f07061ddc8b6983b00b61d3c007816b0e0a3f0400092c31fa1003e82189f30192104a005c003001e00f4008805b023e05a45a58b39167a08542cc83f11556002c4f9860917821c6c459808b111202ac1878567281e2eec5a1400b80b617642ee800a801f01cc00e400d802201045c440058de61bc40144003800a009401e800f0826010c00a805b00063d8c003c0110b325a0a001c011001a60d40028025002600f400784130086005402d80070d7a05a4be796f125b6006400d80b932be012414582fd022204340e9804700ae02cc03482c30d56000c010802b017e2dc404b8599182d00ae10a902921b900862488ed6803700440b48005001a003c0038015004a00f4209804300260064c1a96f125b60dcc24f843d267500660089835004a5bc496d81cd2f720a2c05c849e802700440028025007a003c2098043002a001c00686bd02d23c4ca938059014e175c134825b0596015c78080ab0cee0204b04801b002602e411c8c3a802b01cc0064007801a01cc008800d069202ec05e8343018200f40128005001e010c209983505b605a402d8015059e0bc400380190cbe00ac10a80bf00422dc2015d0171d023bf4806803701b2538c40387bd012100660078025000a3ce40b48005001a00f40129835001e03041a180bd0176) (ReplayFast.packedGroup 3 0x45b400380af011e06cc0d78867016a00242ec858d00f6121c5318bab00fa1a3c01c400787c260f4c9c400580e2016c000803d001a16640b480030086047c105816b042a02645b68b71167217743a780630eee60ec8b681a31f9e53fc44e991880030004055816900160e0c001811f00e2018c03f983f0cee02040428c3b0902124406080b9018601f453180052286344c8a2907d0046429a002c00700b50006008816900160e0c001811f00e2018c02d87770002009c0bc816f171260ec8b680171f090006031877700e2016c0b4800b0706000c08f983b22da30fc061921f00022ebc5b8821520aa410c00292c320ad)) (q (ReplayFast.packedGroup 2 0x7a404680250002025400183ef002202fc53b8a6f14ce11240388a6d0a2a12a45388c7d009e121c31e803d05a6018c3bb8775003e1cd439c85572f1a01bc85a80bd01420c0a001c0ad00030094008800100ea000a000c001007a027c0028001007a0034021800307ee01c402d8599023e05a403187750eee) (ReplayFast.packedGroup 0 0x1940258003306a00040128c7c800700040128c7d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42205 : (runProg 6 (evenMask 217) (s42205,get4 s42205 0) p42205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h96 h100 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have good : Claims4 f s42205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,Z7391,(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5502 u127 127),Z1563,Z1563⟩,⟨Z2461,(R Z6546 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u100 Z185 100),Z3692,(R Z7548 u108 108),(R u100 Z185 100)⟩,⟨Z935,(R Z4858 u127 127),Z935,Z935⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5632 u96 96),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2659,Z6784,Z2659,Z2659⟩⟩,⟨⟨Z386,Z3880,(R Z7732 u116 116),Z386⟩,⟨(R Z1127 u94 94),Z5266,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2013 71),Z5854,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2908,Z6950,Z2908,Z2908⟩⟩,⟨⟨(R Z571 u28 28),Z4362,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1340 u94 94),Z5376,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2230 107),(R Z6218 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3231,Z7191,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,Z7428,(R u65 Z23 65)⟩,⟨(R u78 Z785 78),(R Z4771 u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1614,Z5537,Z1614,Z1614⟩,⟨Z2504,Z6626,Z2504,Z2504⟩⟩,⟨⟨(R u78 Z290 78),Z3738,(R Z7594 u28 28),(R u78 Z290 78)⟩,⟨(R u84 Z999 84),Z4895,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5712,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z6819 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z443,Z4030,(R Z7753 u28 28),Z443⟩,⟨(R u71 Z1165 71),(R Z5297 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u36 36),Z5978,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2946 57),(R Z6996 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4430 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1376,Z5405,Z1376,Z1376⟩,⟨(R (R Z2264 u36 36) u43 43),Z6330,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3328,Z7227,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,Z7456,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4793,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5571 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6698 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R Z7651 u28 28),(R u71 Z319 71)⟩,⟨Z1044,(R Z5207 u127 127),Z1044,Z1044⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R u126 Z2812 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4246,(R Z7791 u108 108),(R u78 Z483 78)⟩,⟨(R Z1208 u20 20),Z5320,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2080,Z6054,Z2080,Z2080⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7049 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4523,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1424,Z5428,Z1424,Z1424⟩,⟨(R Z2345 u125 125),(R Z6394 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z7261 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,Z7504,(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z4821,Z895,Z895⟩,⟨(R u100 Z1750 100),(R Z5605 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2617,Z6751,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R Z7694 u28 28),(R u7 Z339 7)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨Z1975,Z5786,Z1975,Z1975⟩,⟨Z2850,Z6893,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z532 107),Z4306,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u121 Z1274 121),(R Z5341 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,Z6134,Z2140,Z2140⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4627,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5459,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2411,(R Z6478 u108 108),Z2411,Z2411⟩,⟨Z3427,Z7315,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7400,(R u1 Z7 1)⟩,⟨Z754,(R Z4691 u127 127),Z754,Z754⟩,⟨Z1574,(R Z5510 u96 96),Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3708,(R (R Z7562 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z4865,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1805 107),(R (R Z5637 u96 96) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2663 u116 116),(R Z6791 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R (R Z7737 u28 28) u108 108),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5861 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,(R Z6972 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z575,(R Z4371 u96 96),Z575,Z575⟩,⟨Z1361,(R Z5381 u127 127),Z1361,Z1361⟩,⟨(R u107 Z2235 107),Z6250,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3301 126),(R Z7200 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,Z7435,(R u65 Z31 65)⟩,⟨(R u78 Z797 78),Z4778,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z5543,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6642,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z296 u69 69),Z3753,(R (R Z7628 u108 108) u116 116),(R Z296 u69 69)⟩,⟨(R u84 Z1007 84),(R Z4903 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),Z5727,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),Z6824,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z460,(R Z4046 u127 127),(R (R Z7759 u28 28) u108 108),Z460⟩,⟨(R u71 Z1172 71),(R Z5302 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5994,Z2059,Z2059⟩,⟨(R u121 Z2951 121),(R Z7005 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4441 u96 96),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1381,Z5410,Z1381,Z1381⟩,⟨Z2308,Z6346,Z2308,Z2308⟩,⟨Z3339,Z7233,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3611,Z7460,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z4798 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5576 u127 127),Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z6717,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3787,(R Z7663 u108 108),(R u71 Z327 71)⟩,⟨Z1051,Z5212,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),Z5768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),(R Z6874 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,Z4259,(R Z7812 u108 108),Z493⟩,⟨(R u84 Z1220 84),Z5325,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2093 57),Z6074,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),(R Z7080 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4535,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1435 84),(R Z5433 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z6414,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z7277,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,Z7513,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R Z4828 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1754 100),(R Z5610 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2626,Z6755,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z343 7),Z3835,Z7700,(R u7 Z343 7)⟩,⟨Z1088,(R Z5239 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R Z5827 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2863 117),(R Z6897 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z546,Z4314,Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5346 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6154 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3104,Z7144,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),Z4639,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5471,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2426 u43 43),Z6498,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3433,Z7340,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,Z7405,(R u1 Z14 1)⟩,⟨Z775,Z4703,Z775,Z775⟩,⟨(R Z1600 u96 96),(R Z5515 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2488,Z6582,Z2488,Z2488⟩⟩,⟨⟨(R Z268 u14 14),Z3725,(R Z7578 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z947 84),Z4884,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1851 100),(R (R Z5642 u96 96) u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2668,Z6797,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3955,(R Z7742 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5286,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2032,(R Z5868 u127 127),Z2032,Z2032⟩,⟨(R Z2927 u116 116),(R Z6980 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z583,Z4399,Z583,Z583⟩,⟨(R Z1365 u28 28),Z5395,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6294,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3317,Z7206,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7440 u108 108),Z35⟩,⟨Z811,(R Z4783 u127 127),Z811,Z811⟩,⟨(R u1 Z1674 1),Z5548,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6666 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3758,Z7638,(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),Z5197,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1905 117),Z5735,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6831,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4203 u96 96),(R (R Z7766 u28 28) u116 116),(R u78 Z467 78)⟩,⟨Z1184,Z5310,Z1184,Z1184⟩,⟨(R u100 Z2068 100),Z6010,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2956 121),(R Z7027 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4450 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1388,(R Z5417 u127 127),Z1388,Z1388⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6362 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R Z7475 u108 108),(R u65 Z67 65)⟩,⟨Z864,Z4806,Z864,Z864⟩,⟨(R Z1736 u36 36),Z5584,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2596,Z6731,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z331 71),Z3800,Z7679,(R u71 Z331 71)⟩,⟨(R u117 Z1058 117),(R Z5221 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z5773 u127 127),Z1954,Z1954⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R Z515 u43 43),Z4275,(R Z7829 u108 108),(R Z515 u43 43)⟩,⟨(R Z1232 u96 96),Z5330,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2119 121),(R Z6094 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z7098,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4570,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1447,(R Z5438 u96 96),Z1447,Z1447⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6430,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3412,(R Z7289 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z7518 u108 108),(R Z163 u36 36)⟩,⟨(R u84 Z906 84),(R Z4833 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,(R Z5615 u96 96),Z1763,Z1763⟩,⟨Z2635,(R Z6762 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R Z7714 u108 108),(R u71 Z363 71)⟩,⟨Z1105,(R Z5244 u96 96),Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5840,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2884,Z6903,Z2884,Z2884⟩⟩,⟨⟨Z551,Z4325,Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5351 u96 96) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2180,Z6174,Z2180,Z2180⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7168 u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5492,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2431,Z6514,Z2431,Z2431⟩,⟨Z3443,(R Z7353 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R Z7419 u108 108),(R u1 Z18 1)⟩,⟨(R Z779 u14 14),Z4722,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5520 u96 96) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2500,Z6598,Z2500,Z2500⟩⟩,⟨⟨Z286,Z3732,(R Z7590 u28 28),Z286⟩,⟨Z958,Z4889,Z958,Z958⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5650 u96 96),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6802 u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3997 u96 96),(R Z7747 u28 28),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2046,Z5962,Z2046,Z2046⟩,⟨(R u57 Z2939 57),Z6991,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4418 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1372,Z5400,Z1372,Z1372⟩,⟨Z2255,Z6314,Z2255,Z2255⟩,⟨Z3322,(R Z7211 u108 108),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z7450 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),Z4788,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6682 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R Z7647 u28 28),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5202,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1914 117),Z5740,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6839 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z476,Z4223,(R Z7783 u108 108),Z476⟩,⟨(R Z1203 u20 20),(R Z5314 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2073 100),Z6026,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2963 121),(R Z7036 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,(R Z4462 u96 96),Z637,Z637⟩,⟨Z1392,Z5423,Z1392,Z1392⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3372,(R Z7248 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7488 u116 116),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z4816,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1741 100),(R Z5600 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2610 u116 116),(R Z6744 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R Z7688 u28 28),(R u7 Z335 7)⟩,⟨(R Z1070 u69 69),Z5228,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1963,(R Z5778 u127 127),Z1963,Z1963⟩,⟨Z2843,Z6889,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z523 107),Z4291,(R Z7839 u108 108),(R u107 Z523 107)⟩,⟨(R u121 Z1265 121),Z5335,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7114 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4582,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1485,Z5454,Z1485,Z1485⟩,⟨Z2401,Z6446,Z2401,Z2401⟩,⟨Z3420,Z7301,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3675,Z7533,(R u84 Z181 84)⟩,⟨Z910,Z4853,Z910,Z910⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5627 u96 96),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2655,Z6774,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z3864,(R Z7723 u108 108),(R u71 Z367 71)⟩,⟨Z1118,Z5260,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5845,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6920,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4342,Z559,Z559⟩,⟨Z1328,Z5371,Z1328,Z1328⟩,⟨Z2187,(R Z6194 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z7179,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5497,Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6530,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3449,Z7367,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,(R (R Z7393 u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4682,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,Z5506,Z1566,Z1566⟩,⟨Z2463,(R Z6550 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3694,(R Z7553 u108 108),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z938 u20 20),Z4861,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1794 100),(R Z5633 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2660 u116 116),Z6785,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z387,Z3881,(R Z7734 u28 28),Z387⟩,⟨(R Z1128 u94 94),(R Z5267 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2912,(R Z6955 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z572 u28 28),(R Z4366 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1341,Z5377,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6222,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7192 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7430 u108 108),(R u65 Z25 65)⟩,⟨(R u78 Z788 78),Z4774,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u30 Z1620 30),Z5539,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2505 u108 108),Z6630,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u78 Z291 78),Z3739,(R (R Z7595 u28 28) u116 116),(R u78 Z291 78)⟩,⟨(R u84 Z1001 84),Z4896,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1873,Z5714,Z1873,Z1873⟩,⟨(R u117 Z2755 117),Z6820,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z450,Z4031,(R Z7754 u28 28),Z450⟩,⟨(R u71 Z1167 71),Z5298,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2056 u36 36),Z5982,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z2947 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,(R Z4431 u96 96),Z599,Z599⟩,⟨Z1377,Z5406,Z1377,Z1377⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6334 u108 108),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3333,Z7229,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7457 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4794,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5572,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z6702 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z320 71),Z3782,Z7652,(R u71 Z320 71)⟩,⟨(R Z1046 u53 53),Z5208,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨(R u126 Z2813 126),(R Z6852 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4251 u127 127),(R (R Z7792 u108 108) u116 116),(R u78 Z484 78)⟩,⟨(R u84 Z1209 84),Z5321,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4527,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1428 84),Z5429,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2346 u125 125),Z6398,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,Z7506,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4824,Z897,Z897⟩,⟨(R u100 Z1751 100),(R Z5606 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z6752,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R (R Z7695 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1082,(R Z5234 u127 127),Z1082,Z1082⟩,⟨Z1976,(R Z5788 u127 127),Z1976,Z1976⟩,⟨(R u117 Z2852 117),Z6894,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u107 Z535 107),Z4307,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1276 121),(R Z5342 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7141 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4630,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5466,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2422 u43 43),(R Z6486 u116 116),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3428,(R Z7322 u28 28),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7401 u28 28),(R u1 Z9 1)⟩,⟨Z758,Z4698,Z758,Z758⟩,⟨Z1579,(R Z5511 u96 96),Z1579,Z1579⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6566 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,(R Z7563 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z4866,Z943,Z943⟩,⟨(R u107 Z1808 107),(R Z5638 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2664 u116 116),Z6794,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R Z7738 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),Z5274,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5862 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2924,Z6973,Z2924,Z2924⟩⟩,⟨⟨Z577,Z4379,Z577,Z577⟩,⟨(R Z1362 u28 28),Z5391,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6258,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3302 126),Z7203,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7436,(R u65 Z32 65)⟩,⟨(R u78 Z799 78),Z4779,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1666 1),Z5544,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z6646 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3754,(R Z7629 u108 108),(R u7 Z302 7)⟩,⟨(R u84 Z1008 84),Z5193,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1900 117),Z5729,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R Z6825 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4190,(R (R Z7761 u28 28) u116 116),(R Z461 u14 14)⟩,⟨(R u71 Z1174 71),Z5304,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),Z5998,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2952 121),(R Z7012 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,(R Z4442 u96 96),Z625,Z625⟩,⟨Z1384,(R Z5411 u127 127),Z1384,Z1384⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,⟨Z3341,(R Z7234 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7462,(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z4799,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1731,Z5578,Z1731,Z1731⟩,⟨(R Z2584 u58 58),Z6719,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3789,(R Z7669 u108 108),(R u71 Z328 71)⟩,⟨(R u117 Z1053 117),Z5215,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5769,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,(R (R Z6879 u108 108) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z496,(R Z4263 u96 96),(R Z7814 u108 108),Z496⟩,⟨(R u84 Z1221 84),(R Z5326 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6078,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4551 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1436,(R Z5435 u96 96),Z1436,Z1436⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6418,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3386,(R Z7279 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z7514,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),(R Z4830 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,(R Z5611 u96 96),Z1756,Z1756⟩,⟨Z2630,Z6758,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R Z7701 u108 108),(R u7 Z344 7)⟩,⟨(R u30 Z1090 30),(R Z5240 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1986 7),Z5829,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2864 117),Z6898,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z547,Z4315,Z547,Z547⟩,⟨Z1288,(R Z5347 u96 96),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),Z6158,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7158,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4647 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5472 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2427 u43 43),Z6502,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3437,(R Z7343 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7407 u108 108),(R u1 Z15 1)⟩,⟨Z776,(R Z4706 u127 127),Z776,Z776⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5516 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2489,(R Z6586 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R Z269 u14 14),Z3727,Z7587,(R Z269 u14 14)⟩,⟨(R u84 Z948 84),Z4886,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1857 100),(R Z5644 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2671,Z6798,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z424 65),Z3986,(R Z7743 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),Z5287,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2038,(R Z5872 u127 127),Z2038,Z2038⟩,⟨Z2928,Z6983,Z2928,Z2928⟩⟩,⟨⟨Z584,Z4403,Z584,Z584⟩,⟨(R Z1366 u28 28),(R Z5396 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6298,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3318,Z7207,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z4784,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5549,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6670,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3759,(R Z7639 u108 108),(R u7 Z308 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5198,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1908,Z5736,Z1908,Z1908⟩,⟨(R (R u117 Z2770 117) u125 125),Z6833,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z469,Z4211,(R Z7767 u28 28),Z469⟩,⟨Z1191,(R Z5311 u127 127),Z1191,Z1191⟩,⟨(R u100 Z2069 100),(R Z6014 u108 108),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2957 121),Z7030,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4451 u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1389,(R Z5418 u96 96),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),Z6366,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7479 u108 108),(R u65 Z68 65)⟩,⟨Z873,Z4811,Z873,Z873⟩,⟨(R Z1738 u36 36),(R Z5585 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2605,Z6733,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z332 71),Z3818,(R Z7682 u108 108),(R u71 Z332 71)⟩,⟨(R u117 Z1062 117),(R Z5222 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1955,Z5774,Z1955,Z1955⟩,⟨Z2833,Z6886,Z2833,Z2833⟩⟩,⟨⟨(R Z517 u43 43),Z4283,(R Z7833 u108 108),(R Z517 u43 43)⟩,⟨Z1235,Z5332,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6102,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7103 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4571,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1461,(R Z5440 u96 96),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R Z6434 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3413,Z7293,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3671,(R Z7522 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨Z907,(R Z4835 u96 96),Z907,Z907⟩,⟨Z1765,(R (R Z5616 u96 96) u127 127),Z1765,Z1765⟩,⟨Z2637,Z6764,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z364 71),Z3861,Z7717,(R u71 Z364 71)⟩,⟨Z1108,(R Z5245 u96 96),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5841,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2885,Z6906,Z2885,Z2885⟩⟩,⟨⟨Z553,Z4327,Z553,Z553⟩,⟨Z1316,Z5365,Z1316,Z1316⟩,⟨(R Z2183 u108 108),Z6178,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3200 126),(R Z7169 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5493 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2432 107),(R Z6518 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3445,(R Z7355 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z7421 u116 116),(R u65 Z19 65)⟩,⟨(R Z780 u14 14),(R Z4727 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1605 u127 127),Z5532,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2501 u108 108),(R Z6614 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u78 Z287 78),Z3733,(R Z7591 u28 28),(R u78 Z287 78)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R Z5651 u96 96) u127 127),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6808 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3998 u96 96),(R (R Z7750 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨(R u57 Z2940 57),(R Z6992 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4419 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1373,Z5401,Z1373,Z1373⟩,⟨Z2258,Z6318,Z2258,Z2258⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R (R Z7451 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),Z4789,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6686,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3775,(R (R Z7648 u28 28) u108 108),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5203,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1919 u69 69),Z5741,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6843 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4226,(R Z7787 u108 108),(R u78 Z477 78)⟩,⟨(R Z1204 u20 20),Z5316,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u100 Z2074 100),Z6030,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7038,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z641,(R Z4463 u96 96),Z641,Z641⟩,⟨Z1393,Z5424,Z1393,Z1393⟩,⟨Z2339,Z6382,Z2339,Z2339⟩,⟨Z3373,(R (R Z7253 u28 28) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3637,(R Z7491 u28 28),Z87⟩,⟨(R u84 Z891 84),Z4818,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R Z5601 u96 96),Z1743,Z1743⟩,⟨Z2611,(R Z6746 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R Z7689 u28 28),(R u7 Z336 7)⟩,⟨Z1076,Z5229,Z1076,Z1076⟩,⟨Z1966,Z5780,Z1966,Z1966⟩,⟨(R Z2847 u53 53),Z6890,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z525,Z4294,(R (R Z7844 u108 108) u116 116),Z525⟩,⟨(R u121 Z1268 121),Z5337,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),(R Z7124 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4583,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1487,Z5456,Z1487,Z1487⟩,⟨Z2403,Z6450,Z2403,Z2403⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3689,Z7534,(R u100 Z182 100)⟩,⟨Z915,Z4854,Z915,Z915⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5629 u96 96),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2656,Z6779,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z3866,Z7724,(R u71 Z368 71)⟩,⟨Z1121,Z5261,Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z5846 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6928 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z561,Z4347,Z561,Z561⟩,⟨(R Z1336 u94 94),(R Z5372 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2188 u108 108),Z6198,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),Z7185,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4667,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1557,(R Z5498 u127 127),Z1557,Z1557⟩,⟨(R Z2451 u127 127),(R Z6534 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3469,Z7383,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7394 u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4686,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1571,(R Z5507 u127 127),Z1571,Z1571⟩,⟨Z2472,(R (R Z6554 u28 28) u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3696,(R Z7557 u108 108),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z940 u20 20),Z4862,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z5635 u96 96),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R Z2661 u116 116),Z6787,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R Z7735 u28 28),(R u1 Z389 1)⟩,⟨Z1129,Z5270,Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R Z5856 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2913,(R Z6961 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z573,(R Z4369 u96 96),Z573,Z573⟩,⟨Z1352,Z5379,Z1352,Z1352⟩,⟨(R u107 Z2233 107),(R Z6226 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7193,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,(R Z7432 u116 116),(R u65 Z26 65)⟩,⟨Z791,Z4776,Z791,Z791⟩,⟨(R (R Z1631 u28 28) u64 64),Z5540,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2506 u108 108),Z6634,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z292,Z3750,(R Z7596 u28 28),Z292⟩,⟨(R u84 Z1002 84),(R Z4897 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z5715,Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z6821,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z454,Z4038,(R (R Z7755 u28 28) u108 108),Z454⟩,⟨(R u71 Z1169 71),Z5300,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),Z5986,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6999 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4437 u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1378,(R Z5407 u127 127),Z1378,Z1378⟩,⟨(R (R Z2267 u36 36) u43 43),Z6338,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3335,Z7230,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,Z7458,(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4796,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5574,Z1706,Z1706⟩,⟨Z2576,(R Z6710 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z3784,Z7655,(R u71 Z321 71)⟩,⟨(R Z1047 u53 53),(R Z5209 u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,(R Z5752 u127 127),Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z6857,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4254,(R Z7793 u108 108),(R u78 Z485 78)⟩,⟨Z1212,Z5322,Z1212,Z1212⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z682 78),Z4531,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u84 Z1429 84),(R Z5430 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2377 126),Z6406,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7274 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,Z7507,(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R Z4825 u127 127),Z899,Z899⟩,⟨(R u100 Z1752 100),(R (R Z5607 u96 96) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2620,Z6753,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z341 7),Z3830,(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R u30 Z1084 30),(R Z5236 u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u117 Z2854 117),Z6895,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4310 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1277 121),(R Z5344 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7142,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5467,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2423 u43 43),Z6490,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3430,Z7338,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7402,(R u1 Z12 1)⟩,⟨Z765,Z4699,Z765,Z765⟩,⟨Z1590,(R Z5513 u96 96),Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),Z6570,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,(R Z7568 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),(R Z4867 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1845 100),(R Z5640 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2665,Z6795,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R (R Z7739 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5275,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5866,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2925 u116 116),Z6977,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z578,Z4383,Z578,Z578⟩,⟨(R Z1363 u28 28),Z5392,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6278 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3304 126),Z7204,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7438,(R u65 Z33 65)⟩,⟨Z802,Z4781,Z802,Z802⟩,⟨(R u1 Z1668 1),Z5545,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),Z6650,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3756,(R Z7633 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1010 84),Z5194,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R Z5731 u127 127),Z1902,Z1902⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6827 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),Z4191,(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z462 u14 14)⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2062 100),Z6002,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u121 Z2953 121),(R Z7018 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4443 u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1385,Z5415,Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z6354,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3351,Z7235,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z7470 u108 108),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z4800 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u36 36),Z5579,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6720,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3795,(R Z7674 u108 108),(R u71 Z329 71)⟩,⟨Z1054,Z5217,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),Z5771,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,(R Z6880 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z499,Z4271,(R Z7819 u108 108),Z499⟩,⟨Z1224,(R Z5327 u96 96),Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6082,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z7086,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4565,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1440 84),(R Z5436 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2386 126),Z6422,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7283 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7516,Z141⟩,⟨(R u84 Z904 84),(R Z4831 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,(R Z5612 u96 96),Z1757,Z1757⟩,⟨Z2632,Z6759,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R Z7703 u116 116),(R u71 Z361 71)⟩,⟨(R u30 Z1093 30),(R Z5241 u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1987 7),(R Z5831 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2876 u127 127),(R Z6899 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z548,(R Z4318 u96 96),Z548,Z548⟩,⟨Z1296,(R Z5349 u96 96),Z1296,Z1296⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6162 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3120 u108 108),(R Z7159 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z720 7),Z4649,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5488,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u107 Z2428 107),Z6506,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3439,Z7348,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨Z777,(R Z4707 u127 127),Z777,Z777⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5518 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2490,Z6590,Z2490,Z2490⟩⟩,⟨⟨Z270,Z3729,(R Z7588 u28 28),Z270⟩,⟨(R u84 Z950 84),Z4887,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z5645 u96 96),(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2677,Z6800,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),Z3990,(R Z7745 u28 28),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5289,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,Z5954,Z2044,Z2044⟩,⟨(R Z2929 u116 116),Z6987,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z586,Z4411,Z586,Z586⟩,⟨Z1369,Z5397,Z1369,Z1369⟩,⟨(R u107 Z2241 107),Z6306,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3319,Z7209,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4785,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5550 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6674 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3760,(R Z7643 u28 28),(R u7 Z309 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5200,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1909 117),(R Z5737 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6835 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z472 78),Z4214,(R Z7772 u108 108),(R u78 Z472 78)⟩,⟨Z1197,(R Z5312 u127 127),Z1197,Z1197⟩,⟨Z2071,Z6018,Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4458 u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1390,Z5420,Z1390,Z1390⟩,⟨Z2323,Z6370,Z2323,Z2323⟩,⟨Z3357,(R Z7244 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R (R Z7484 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z882,(R Z4812 u127 127),Z882,Z882⟩,⟨(R u100 Z1739 100),(R Z5586 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2607 u116 116),(R Z6738 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3821,(R (R Z7683 u108 108) u116 116),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u117 Z1064 117),Z5224,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨Z2834,Z6887,Z2834,Z2834⟩⟩,⟨⟨(R Z518 u43 43),Z4286,(R Z7837 u108 108),(R Z518 u43 43)⟩,⟨(R u57 Z1239 57),Z5333,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6110,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7108 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4578,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1473 u61 61),(R Z5441 u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6438,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3672,(R (R Z7527 u28 28) u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨Z908,(R Z4836 u96 96),Z908,Z908⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5625 u96 96),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2651,Z6765,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z3862,Z7718,(R u71 Z365 71)⟩,⟨Z1112,(R (R Z5246 u96 96) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5842 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R Z6907 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z555,Z4330,Z555,Z555⟩,⟨Z1317,Z5366,Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z6182,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3201 126),(R Z7172 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4662,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u30 (R Z1521 u14 14) 30),Z5494,(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,⟨(R u107 Z2434 107),Z6522,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R (R Z7360 u28 28) u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7424 u28 28),(R u65 Z21 65)⟩,⟨(R Z782 u14 14),(R Z4730 u127 127),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u30 Z1608 30),Z5534,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2502 u108 108),Z6618,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u78 Z288 78),Z3735,(R Z7592 u28 28),(R u78 Z288 78)⟩,⟨(R u84 Z997 84),Z4892,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z5652 u96 96) u127 127),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u117 Z2748 117),(R Z6814 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,Z4010,(R Z7751 u28 28),Z436⟩,⟨(R u71 Z1161 71),Z5295,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u36 36),Z5970,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2941 57),(R Z6993 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4427 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1374,(R Z5402 u127 127),Z1374,Z1374⟩,⟨Z2261,Z6322,Z2261,Z2261⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7454,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4791,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6690 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3776,(R Z7649 u28 28),(R u7 Z316 7)⟩,⟨Z1023,Z5205,Z1023,Z1023⟩,⟨Z1924,(R Z5742 u127 127),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4231,Z7788,(R u78 Z478 78)⟩,⟨(R Z1205 u20 20),Z5317,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2075 100),Z6046,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4466 u96 96) u127 127),Z644,Z644⟩,⟨(R u84 Z1422 84),Z5425,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2342 u125 125),(R Z6386 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3641,Z7501,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z4819,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,(R Z5602 u96 96),Z1746,Z1746⟩,⟨(R Z2612 u116 116),Z6749,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3826,(R Z7690 u28 28),(R u7 Z337 7)⟩,⟨Z1077,Z5230,Z1077,Z1077⟩,⟨Z1971,Z5781,Z1971,Z1971⟩,⟨(R Z2848 u53 53),(R Z6891 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u107 Z526 107),Z4295,(R Z7845 u108 108),(R u107 Z526 107)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z6126,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4587 u127 127),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2404,(R Z6454 u28 28),Z2404,Z2404⟩,⟨Z3424,Z7312,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3690,(R Z7535 u108 108),(R u100 (R u84 Z183 84) 100)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨(R Z1791 u43 43),(R Z5630 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,Z6781,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z3868,(R (R Z7728 u108 108) u116 116),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),Z5263,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2010 71),Z5850,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6937,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z564,Z4350,Z564,Z564⟩,⟨(R Z1337 u94 94),Z5374,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2226 107),Z6202,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),Z7188,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4670 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z5500,Z1560,Z1560⟩,⟨Z2454,(R Z6538 u28 28),Z2454,Z2454⟩,⟨Z3470,(R Z7384 u108 108),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7399,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z4690 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1572,(R Z5508 u127 127),Z1572,Z1572⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6558 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3707,(R Z7561 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),Z4863,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5636 u96 96),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2662 u116 116),(R Z6789 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R Z7736 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5271,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5860,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2914,Z6971,Z2914,Z2914⟩⟩,⟨⟨Z574,(R Z4370 u96 96),Z574,Z574⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨(R u107 Z2234 107),Z6230,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7198 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7434 u28 28),(R u65 Z27 65)⟩,⟨(R u78 Z795 78),Z4777,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1659,(R Z5541 u127 127),Z1659,Z1659⟩,⟨Z2507,(R Z6638 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u78 Z293 78),Z3752,(R Z7601 u108 108),(R u78 Z293 78)⟩,⟨(R u84 Z1004 84),Z4901,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1894 u53 53),(R Z5716 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),Z6823,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z456,Z4042,(R Z7756 u28 28),Z456⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5990 u28 28),Z2058,Z2058⟩,⟨(R u121 Z2949 121),(R Z7000 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4439 u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨Z2295,(R Z6342 u116 116),Z2295,Z2295⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3610,(R Z7459 u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4797,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5575,Z1712,Z1712⟩,⟨(R (R Z2581 u54 54) u58 58),Z6713,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R Z7656 u108 108),(R u71 Z322 71)⟩,⟨(R Z1049 u53 53),Z5211,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5763,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z6865 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z490,Z4255,(R Z7796 u116 116),Z490⟩,⟨(R u84 Z1215 84),Z5324,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2091 57),Z6066,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),(R Z7078 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4534,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),(R Z5432 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2380 126),(R Z6410 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7276 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R Z7508 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R Z4827 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1753 100),(R Z5609 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z342 7),Z3833,Z7697,(R u7 Z342 7)⟩,⟨(R u30 Z1087 30),(R Z5237 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1981 7),Z5825,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2855 117),Z6896,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z540,(R Z4311 u127 127),Z540,Z540⟩,⟨(R u121 Z1279 121),(R Z5345 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6150,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7143 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4638,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z5468,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2425,(R Z6494 u28 28),Z2425,Z2425⟩,⟨Z3432,(R Z7339 u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,Z7403,(R u1 Z13 1)⟩,⟨Z768,Z4702,Z768,Z768⟩,⟨Z1591,(R Z5514 u96 96),Z1591,Z1591⟩,⟨Z2482,Z6574,Z2482,Z2482⟩⟩,⟨⟨Z247,Z3715,(R Z7574 u108 108),Z247⟩,⟨(R u84 Z945 84),Z4883,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1848 100),(R Z5641 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2667,(R Z6796 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z421 65),Z3895,(R Z7740 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5276 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z5867 u127 127),Z2030,Z2030⟩,⟨(R Z2926 u116 116),(R Z6978 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z580,Z4391,Z580,Z580⟩,⟨(R Z1364 u28 28),Z5394,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6286 u116 116),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7205 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,Z7439,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z809 u96 96),Z4782,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1672 1),Z5546,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z6658 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3757,Z7635,(R u7 Z305 7)⟩,⟨(R u84 Z1013 84),(R Z5195 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1903 117),Z5733,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6830,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z464,Z4199,(R (R Z7765 u28 28) u108 108),Z464⟩,⟨Z1182,(R Z5306 u127 127),Z1182,Z1182⟩,⟨(R u100 Z2067 100),Z6006,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2955 121),(R Z7023 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4447 u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1386,(R Z5416 u127 127),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),Z6358,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3352,Z7240,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R Z7472 u116 116),(R u65 Z66 65)⟩,⟨Z859,Z4803,Z859,Z859⟩,⟨(R Z1735 u36 36),(R Z5580 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6721 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3799,(R Z7678 u108 108),(R u71 Z330 71)⟩,⟨(R u117 Z1056 117),Z5220,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z5772,Z1951,Z1951⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨Z514,Z4274,(R Z7823 u108 108),Z514⟩,⟨(R u84 Z1227 84),Z5329,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),(R Z6086 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4567,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1443 u96 96),(R Z5437 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u126 Z2388 126),Z6426,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,(R (R Z7288 u108 108) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,Z7517,(R Z162 u20 20)⟩,⟨(R u84 Z905 84),(R Z4832 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,(R Z5614 u96 96),Z1758,Z1758⟩,⟨Z2634,(R Z6760 u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z3859,Z7707,(R u71 Z362 71)⟩,⟨Z1103,(R Z5242 u96 96),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5838,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨Z550,(R Z4319 u96 96),Z550,Z550⟩,⟨(R u30 Z1305 30),(R Z5350 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2171,Z6166,Z2171,Z2171⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7163 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z722 7),Z4651,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5489,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2429,Z6510,Z2429,Z2429⟩,⟨Z3441,(R Z7349 u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,Z7414,(R u1 Z17 1)⟩,⟨Z778,Z4721,Z778,Z778⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5519 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2495,(R Z6594 u116 116),Z2495,Z2495⟩⟩,⟨⟨(R Z271 u14 14),Z3730,(R Z7589 u28 28),(R Z271 u14 14)⟩,⟨(R u84 Z952 84),(R Z4888 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5646 u96 96) u127 127),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6801,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z428 65),Z3994,(R (R Z7746 u28 28) u116 116),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2045,Z5958,Z2045,Z2045⟩,⟨(R Z2930 u116 116),(R Z6988 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z589,Z4414,Z589,Z589⟩,⟨Z1370,Z5398,Z1370,Z1370⟩,⟨Z2254,(R Z6310 u28 28),Z2254,Z2254⟩,⟨Z3321,Z7210,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7449 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4786 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6678,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3762,(R Z7645 u28 28),(R u7 Z310 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5201,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1911 117),Z5738,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6837 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4215,(R Z7778 u108 108),(R u78 Z473 78)⟩,⟨Z1198,Z5313,Z1198,Z1198⟩,⟨Z2072,(R Z6022 u116 116),Z2072,Z2072⟩,⟨(R u121 Z2962 121),(R Z7033 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4459 u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1391,Z5421,Z1391,Z1391⟩,⟨Z2332,Z6374,Z2332,Z2332⟩,⟨Z3359,(R Z7246 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7485 u108 108),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R Z4813 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1740 100),(R Z5598 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2608 u116 116),Z6739,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z334,Z3823,(R Z7684 u108 108),Z334⟩,⟨(R u117 Z1067 117),Z5225,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨Z2842,Z6888,Z2842,Z2842⟩⟩,⟨⟨(R Z519 u43 43),Z4290,(R (R Z7838 u108 108) u116 116),(R Z519 u43 43)⟩,⟨(R u57 Z1248 57),Z5334,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6114,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),Z7109,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4581,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1484,(R (R Z5442 u96 96) u127 127),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6442 u116 116),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3417,Z7296,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3674,Z7531,(R (R Z166 u20 20) u36 36)⟩,⟨Z909,(R (R Z4837 u96 96) u127 127),Z909,Z909⟩,⟨(R Z1788 u36 36),(R Z5626 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,Z6768,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R Z7719 u108 108),(R u71 Z366 71)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5844,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2897,(R Z6913 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z557,Z4331,Z557,Z557⟩,⟨Z1322,Z5370,Z1322,Z1322⟩,⟨(R Z2186 u108 108),Z6190,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3202 126),Z7176,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4663,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R u107 Z2438 107),(R Z6526 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3447,Z7365,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7426,(R u65 Z22 65)⟩,⟨Z783,Z4768,Z783,Z783⟩,⟨(R u30 Z1609 30),Z5535,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2503 u108 108),(R Z6622 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z289,Z3737,(R (R Z7593 u28 28) u108 108),Z289⟩,⟨(R u84 Z998 84),(R Z4893 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z5709,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u117 Z2749 117),Z6818,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z440,Z4026,(R (R Z7752 u28 28) u116 116),Z440⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u36 36),Z5974,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4429 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨(R (R Z2263 u36 36) u43 43),Z6326,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3326,(R Z7223 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7455,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4792,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5570,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6694 u108 108) u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R (R Z7650 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1028,Z5206,Z1028,Z1028⟩,⟨Z1925,Z5744,Z1925,Z1925⟩,⟨(R u126 Z2809 126),(R Z6845 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4235,(R Z7789 u116 116),(R u78 Z479 78)⟩,⟨(R Z1207 u20 20),Z5319,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2076,Z6050,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7044,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4467 u96 96) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1423,Z5426,Z1423,Z1423⟩,⟨(R Z2344 u125 125),Z6390,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,(R (R Z7255 u28 28) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,Z7503,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z4820,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1749 100),(R Z5603 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2613,Z6750,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3827,(R (R Z7693 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R u30 Z1078 30),Z5232,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1974,(R Z5782 u127 127),Z1974,Z1974⟩,⟨(R Z2849 u53 53),Z6892,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u107 Z529 107),Z4302,(R (R Z7851 u108 108) u116 116),(R u107 Z529 107)⟩,⟨(R u121 Z1271 121),(R Z5339 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z6130 u28 28),Z2138,Z2138⟩,⟨Z3071,(R (R Z7133 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4623,Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),Z5458,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2409,Z6458,Z2409,Z2409⟩,⟨Z3425,Z7314,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3691,Z7540,(R u84 Z184 84)⟩,⟨Z932,Z4857,Z932,Z932⟩,⟨(R u100 Z1792 100),(R (R Z5631 u96 96) u127 127),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2658,(R Z6783 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z3875,(R Z7729 u108 108),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),Z5265,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5852 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6942 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z570 u28 28),Z4359,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1339 u94 94),Z5375,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2228 107),Z6214,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7190,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4674,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,Z5501,Z1562,Z1562⟩,⟨Z2459,(R Z6542 u28 28),Z2459,Z2459⟩,⟨Z3471,(R Z7390 u116 116),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42205 ok42205)
