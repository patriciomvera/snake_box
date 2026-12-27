import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754095341912116) (lf 90117) (lf 90117)) (node (lf 11141415048) (lf 1130525562193559572) (lf 11141415048) (lf 11141415048)) (lf 14295916691) (lf 3326235)) (node (node (lf 112160656171140) (lf 8855274924974350483510) (lf 112160656171140) (lf 112160656171140)) (node (lf 12550824099) (lf 1130522265135022122) (lf 12550824099) (lf 12550824099)) (lf 136904298930329) (lf 3277151)) (node (node (lf 10256777044238822162438) (lf 981886980462428218) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732417495893935570990) (lf 7453367386077380771848) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15973531814) (lf 819738702179123224)) (node (node (lf 990878240020267148) (lf 981902373625217110) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99135754527527676485877828) (lf 7010483405318030360596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16712130743) (lf 116558702215196))) (node (node (node (lf 1597587) (lf 8265006135112823734324) (lf 1597587) (lf 1597587)) (node (lf 12483649698) (lf 1130534358420930582) (lf 12483649698) (lf 12483649698)) (lf 121510330671253) (lf 3244331)) (node (node (lf 2214731785) (lf 1008906378532159542) (lf 2214731785) (lf 2214731785)) (node (lf 3691307031) (lf 1130525565012131902) (lf 3691307031) (lf 3691307031)) (lf 15101305051) (lf 3359091)) (node (node (lf 1677910025) (lf 119859653066816) (lf 1677910025) (lf 1677910025)) (node (lf 12953567392) (lf 5682263784414951669772) (lf 12953567392) (lf 12953567392)) (lf 7584194605) (lf 9150539907251877609496)) (node (node (lf 10625612834976674545680) (lf 1117024657037197418) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 44535388921869) (lf 7969930269934786052116) (lf 44535388921869) (lf 44535388921869)) (lf 2056379) (lf 6863008545114027376684))) (node (node (node (lf 10000375941) (lf 8855355988668131672116) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 1130500274231050272) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 119311441649815) (lf 3350935)) (node (node (lf 14161207443) (lf 116560447045686) (lf 14161207443) (lf 14161207443)) (node (lf 8120705079) (lf 1130534361910591562) (lf 8120705079) (lf 8120705079)) (lf 123710025195735) (lf 3383707)) (node (node (lf 720660063086346376) (lf 1117010363385823304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295802051) (lf 7453160222693544607756) (lf 14295802051) (lf 14295802051)) (lf 13577312605488510795824) (lf 8264916049926136627228)) (node (node (lf 2617548835) (lf 1130507969201946632) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 7969786161343779700768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3350935) (lf 102266124582956))) (node (node (node (lf 9740205143286557491204) (lf 1008905279691817012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124835161333678096) (lf 1130496976098770982) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 66526963769429) (lf 3178833)) (node (node (lf 117108525703317) (lf 9150666024534118629430) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126004372998013082) (lf 5903624711100845686792) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123709622460577) (lf 8043483061248158040088)) (node (node (lf 12550627475) (lf 119860458373196) (lf 12550627475) (lf 12550627475)) (node (lf 48933703852103) (lf 7969930265536739541004) (lf 48933703852103) (lf 48933703852103)) (lf 2056439) (lf 7527091322972686172188)) (node (node (lf 1351813) (lf 1130500272888872972) (lf 1351813) (lf 1351813)) (node (lf 62128917192781) (lf 936856481612562500) (lf 62128917192781) (lf 62128917192781)) (lf 3244303) (lf 9150566939844758159404)))) (node (node (node (node (lf 286727) (lf 837768491569725492) (lf 286727) (lf 286727)) (node (lf 25841543503907) (lf 1130493676490096662) (lf 25841543503907) (lf 25841543503907)) (lf 14698569923) (lf 3211553)) (node (node (lf 139275) (lf 7527136373262611120182) (lf 139275) (lf 139275)) (node (lf 3557187621) (lf 1130507971886301232) (lf 3557187621) (lf 3557187621)) (lf 1117015867454570648) (lf 3440993)) (node (node (lf 14429659287) (lf 136351925076026) (lf 14429659287) (lf 14429659287)) (node (lf 1432179320012849198) (lf 7674737322161552801800) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 197920146923592) (lf 837753100688637976)) (node (node (lf 1564833) (lf 123159664394326) (lf 1564833) (lf 1564833)) (node (lf 50032947060803) (lf 7305676346494193844244) (lf 50032947060803) (lf 50032947060803)) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 872488965) (lf 918833285130944564) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1130496975293464602) (lf 24741897609229) (lf 24741897609229)) (lf 990909030104334484) (lf 3244337)) (node (node (lf 5436088337) (lf 12214403126) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1130514570298343492) (lf 100617327796375) (lf 100617327796375)) (lf 15101305045) (lf 3449251)) (node (node (lf 2214797333) (lf 12885770304) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 6272559594774731063308) (lf 4765294659) (lf 4765294659)) (lf 1941709) (lf 8855419023669752184856)) (node (node (lf 87046201075363972785569808) (lf 137999850315814) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12249124497688531386380) (lf 999880488116797460) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2056429) (lf 7822239236948668891180))) (node (node (node (lf 13221666949) (lf 8855392017465150701620) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1130517866417356832) (lf 7449485359) (lf 7449485359)) (lf 9076770979996205891734) (lf 3227975)) (node (node (lf 29139004497941) (lf 8265123229802647207990) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120606745) (lf 1130525566756962392) (lf 8120606745) (lf 8120606745)) (lf 1843297) (lf 12080021511)) (node (node (lf 972865490711117960) (lf 1117012562409111624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 954875284410613892) (lf 7305604284502109274124) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507124990128) (lf 6715425576528734748700)) (node (node (lf 11476967587) (lf 1130517864806744072) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 7969930276531855818784) (lf 6376005711) (lf 6376005711)) (lf 3211529) (lf 105564659515436))) (node (node (node (lf 106507) (lf 1080962874132480052) (lf 106507) (lf 106507)) (node (lf 132504104607917) (lf 1130512369261789222) (lf 132504104607917) (lf 132504104607917)) (lf 66526426865689) (lf 3424597)) (node (node (lf 117110136348821) (lf 7527136375461634375738) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124085) (lf 7969660047360073564168) (lf 4094124085) (lf 4094124085)) (lf 1013430876934635680) (lf 6715425574329711493144)) (node (node (lf 981886983818403986) (lf 1080976068272013388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 48933166964745) (lf 7305586274501646270484) (lf 48933166964745) (lf 48933166964745)) (lf 2056371) (lf 9150404801462079504412)) (node (node (lf 1324083581831888902) (lf 936825696159399948) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 132506252353741) (lf 936857581124190278) (lf 132506252353741) (lf 132506252353741)) (lf 3195157) (lf 1080958476085968940)))) (node (node (node (node (lf 286739) (lf 837768493851426868) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 1130507970141470742) (lf 58827831894059) (lf 58827831894059)) (lf 12544308436063486623812) (lf 3162407)) (node (node (lf 385035) (lf 864791191127326774) (lf 385035) (lf 385035)) (node (lf 93091568025196665124454420) (lf 1130525564072607792) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 50033349713947) (lf 3342697)) (node (node (lf 963870386017198226) (lf 12885491776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1581121) (lf 7674755336560062316552) (lf 1581121) (lf 1581121)) (lf 109412288176133265261609002) (lf 954846689523990552)) (node (node (lf 1826971) (lf 123159932829786) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 7453376399873705295892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040054) (lf 810742495758942252))) (node (node (node (lf 1409392645) (lf 1008905279020531764) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1130514567479771162) (lf 97318390292645) (lf 97318390292645)) (lf 52232775720983) (lf 3522869)) (node (node (lf 1812111379) (lf 8855355989767643299894) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 1130517868967493702) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832803997) (lf 3219847)) (node (node (lf 5972959257) (lf 1117004865827602504) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 7305577262904345001996) (lf 13624713411) (lf 13624713411)) (lf 62129856929839) (lf 10201415704)) (node (node (lf 12953329817) (lf 1130484879457419272) (lf 12953329817) (lf 12953329817)) (node (lf 114912724082829) (lf 7969930271034297679894) (lf 114912724082829) (lf 114912724082829)) (lf 3162371) (lf 8855256905078282829868))) (node (node (node (lf 319495) (lf 963869283418030132) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1130534359092019232) (lf 4228243495) (lf 4228243495)) (lf 48934106603593) (lf 3457353)) (node (node (lf 83417800140907063963435012) (lf 119858981978166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 5682227753418909384712) (lf 1531963) (lf 1531963)) (lf 1585320401457315920) (lf 105560230330375)) (node (node (lf 10404368996933625331722) (lf 131948912394312) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12027664488512367419398) (lf 6493974566855176880140) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 958563) (lf 7527082315773431414812)) (node (node (lf 12013887651) (lf 1130534357481406472) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 792723701350400036) (lf 7449731147) (lf 7449731147)) (lf 3326217) (lf 918828889097732140))) (node (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 137999850209318) (lf 3959857203) (lf 3959857203)) (lf 66526426767385) (lf 3359063)) (node (node (lf 7822230218758660702340) (lf 963872580610621498) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 7674521149379438624776) (lf 4362575917) (lf 4362575917)) (lf 1605796) (lf 8264952076524132401176)) (node (node (lf 15944730714125) (lf 136353133035596) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 7010456383720266088468) (lf 44535120437257) (lf 44535120437257)) (lf 958549) (lf 8043618171436002656284)) (node (node (lf 1368227) (lf 1130534357749841932) (lf 1368227) (lf 1368227)) (node (lf 16107962577) (lf 8191291228506517274698) (lf 16107962577) (lf 16107962577)) (lf 3277079) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 864790089333997620) (lf 1204357) (lf 1204357)) (node (lf 102266125508770) (lf 1130517865746268182) (lf 102266125508770) (lf 102266125508770)) (lf 119311307530437) (lf 3309863)) (node (node (lf 1140957193) (lf 918834384642572342) (lf 1140957193) (lf 1140957193)) (node (lf 12148048020) (lf 1130512370872401982) (lf 12148048020) (lf 12148048020)) (lf 9224371956933029675210) (lf 3285391)) (node (node (lf 1677910037) (lf 116561118134336) (lf 1677910037) (lf 1677910037)) (node (lf 35738356162593) (lf 936823496263729160) (lf 35738356162593) (lf 35738356162593)) (lf 7584194667) (lf 1116976278525247512)) (node (node (lf 999903581619568790) (lf 131956025983066) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 119860459299010) (lf 891794097059708948) (lf 119860459299010) (lf 119860459299010)) (lf 1007723) (lf 810742498040643628))) (node (node (node (lf 9463472261) (lf 12080185396) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 1130534358689366042) (lf 130304007577741) (lf 130304007577741)) (lf 119311441748167) (lf 3162431)) (node (node (lf 12013707411) (lf 8265096208204882935862) (lf 12013707411) (lf 12013707411)) (node (lf 4362526773) (lf 1130517869235929162) (lf 4362526773) (lf 4362526773)) (lf 53332690034767) (lf 3441021)) (node (node (lf 119307280507017) (lf 1117009263874179144) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 62129856913457) (lf 6715389547731715719196)) (node (node (lf 123705863938201) (lf 1130493675550572552) (lf 123705863938201) (lf 123705863938201)) (node (lf 114912724033677) (lf 7010483408616565243930) (lf 114912724033677) (lf 114912724033677)) (lf 3252619) (lf 8043618180232095678508))) (node (node (node (lf 40133852274697) (lf 8265123228703135580212) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446957) (lf 1130507971080994852) (lf 62126769446957) (lf 62126769446957)) (lf 53332287348761) (lf 3391821)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178115550791936065562) (lf 7674476113383164837896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123710025212121) (lf 6641530511643681980440)) (node (node (lf 14698127515) (lf 16107044936) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 7969714092754625363980) (lf 44535120453701) (lf 44535120453701)) (lf 1007699) (lf 98966515908636)) (node (node (lf 1351843) (lf 1130491476795719692) (lf 1351843) (lf 1351843)) (node (lf 1712209) (lf 7969885260326791331908) (lf 1712209) (lf 1712209)) (lf 3260685) (lf 9150539918246993887276))) (node (node (node (lf 81000833945388945089052676) (lf 7822257256844736544822) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 1130511270018580522) (lf 12148170899) (lf 12148170899)) (lf 123709622509721) (lf 3440987)) (node (node (lf 47832447000599) (lf 8043744288718243676218) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 7305631303900850290696) (lf 1564735) (lf 1564735)) (lf 16040648871) (lf 7084369463003828371480)) (node (node (lf 88521223348365) (lf 9150566961834990714964) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333810761) (lf 7969687075554907602964) (lf 57730333810761) (lf 57730333810761)) (lf 8121147447) (lf 963856087936204828)) (node (node (lf 11208532105) (lf 1130494775867523092) (lf 11208532105) (lf 11208532105)) (lf 6107619411) (lf 3195163) (lf 819754093060210740))))) (node (node (node (node (node (lf 155653) (lf 8855256909476329340980) (lf 155653) (lf 155653)) (node (lf 11812520072) (lf 1130534358286712852) (lf 11812520072) (lf 11812520072)) (lf 14698602707) (lf 3375389)) (node (node (lf 112161729912964) (lf 9150422830154240180278) (lf 112161729912964) (lf 112161729912964)) (node (lf 12550824083) (lf 1130525563669954602) (lf 12550824083) (lf 12550824083)) (lf 1117015867454570708) (lf 3318163)) (node (node (lf 10268893331) (lf 9150566947541339553850) (lf 10268893331) (lf 10268893331)) (node (lf 1432179870104240182) (lf 7674728314962298044424) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 16510402726) (lf 8855256894083166552088)) (node (node (lf 990879889489035404) (lf 9150566962934502342742) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99135754527527676485861384) (lf 7305631310497920057364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2023639) (lf 119857237147676))) (node (node (node (lf 1597603) (lf 8855301945472603127860) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1130491477735243802) (lf 1417261) (lf 1417261)) (lf 990910679573217476) (lf 3309867)) (node (node (lf 3288473609) (lf 100062672257078) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 138001460822078) (lf 34638307680279) (lf 34638307680279)) (lf 14832853205) (lf 3252619)) (node (node (lf 48929945346057) (lf 9150593972437638709312) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624206496) (lf 5903624713299868942348) (lf 106115624206496) (lf 106115624206496)) (lf 7315497005) (lf 116558433779736)) (node (node (lf 10625756950164750401552) (lf 16107044970) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 42336231399437) (lf 8191291198819703324692) (lf 42336231399437) (lf 42336231399437)) (lf 1007677) (lf 7084369473998944649260))) (node (node (node (lf 11074117765) (lf 9150503893848021368884) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 1130507970812559392) (lf 3288719403) (lf 3288719403)) (lf 118211661586583) (lf 3547567)) (node (node (lf 12013756563) (lf 8265105215404137693238) (lf 12013756563) (lf 12013756563)) (node (lf 8120623129) (lf 1130525566220091472) (lf 8120623129) (lf 8120623129)) (lf 15101321435) (lf 864774695634010123)) (node (node (lf 972865490711134356) (lf 14362001480) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14295867589) (lf 7674521151578461880332) (lf 14295867589) (lf 14295867589)) (lf 13577312604388730732592) (lf 8855211860285916020764)) (node (node (lf 2885984291) (lf 1130511267736879112) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898083468) (lf 7969849211738563002400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3482023) (lf 864785691287486508))) (node (node (node (lf 9740205143287027277830) (lf 8855446060660679245876) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11216124835161333661712) (lf 1130500274633703462) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 53332287332377) (lf 3244369)) (node (node (lf 117108257235077) (lf 131953610063926) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126002723126591642) (lf 7305577260705321746440) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1013431976714764448) (lf 85772107743256)) (node (node (lf 14698111123) (lf 1008918473831350348) (lf 14698111123) (lf 14698111123)) (node (lf 57729796874311) (lf 972854492306014220) (lf 57729796874311) (lf 57729796874311)) (lf 2023635) (lf 7822239228152575868956)) (node (node (lf 12148121765) (lf 1130507969470382092) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192777) (lf 972885278631592004) (lf 62128917192777) (lf 62128917192777)) (lf 3260687) (lf 119858310889516)))) (node (node (node (node (lf 155659) (lf 7527109350565335220276) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 1130494776001740822) (lf 32438747504683) (lf 32438747504683)) (lf 14698569875) (lf 3244321)) (node (node (lf 139271) (lf 7822284278442500816950) (lf 139271) (lf 139271)) (node (lf 4094074917) (lf 1130512369932877872) (lf 4094074917) (lf 4094074917)) (lf 1117015867454554264) (lf 3490145)) (node (node (lf 118209782161559) (lf 954868679756546112) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115691405495) (lf 7969885227341442498568) (lf 106115691405495) (lf 106115691405495)) (lf 61030211084363) (lf 102264782405656)) (node (node (lf 1826977) (lf 14362165334) (lf 1826977) (lf 1826977)) (node (lf 58829979623499) (lf 7969786154746709934100) (lf 58829979623499) (lf 58829979623499)) (lf 8121032793) (lf 6715425585324827770924))) (node (node (node (lf 1409359877) (lf 954862082686779444) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898317) (lf 1130500273828397082) (lf 33538124898317) (lf 33538124898317)) (lf 990910679573102740) (lf 3260721)) (node (node (lf 5436219409) (lf 8043699250522946633782) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1130525565414785092) (lf 105015642742935) (lf 105015642742935)) (lf 15101305037) (lf 3473785)) (node (node (lf 1677893641) (lf 9150666030031676768320) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 6493920523659648335884) (lf 5033730115) (lf 5033730115)) (lf 1941677) (lf 9150566928849641881624)) (node (node (lf 10805813401) (lf 138000521404464) (lf 10805813401) (lf 10805813401)) (node (lf 12249124496039062568972) (lf 7453367393773962166294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2056413) (lf 8043600165833586163756))) (node (node (node (lf 13221798021) (lf 9150539922645040398388) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1130522264463933472) (lf 3154468903) (lf 3154468903)) (lf 9076798001593970114710) (lf 3260743)) (node (node (lf 46731190542357) (lf 981884781439172662) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120705049) (lf 138003608305758) (lf 8120705049) (lf 8120705049)) (lf 53332690018337) (lf 864791188308672523)) (node (node (lf 1269787) (lf 14630469704) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 7674539165976971395084) (lf 1630279) (lf 1630279)) (lf 1085498367919390896) (lf 6862999529118679597084)) (node (node (lf 12013838499) (lf 1130522262853320712) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 936836690403262496) (lf 7449747535) (lf 7449747535)) (lf 3227913) (lf 1008900880974020652))) (node (node (node (lf 221195) (lf 1116991671688314932) (lf 221195) (lf 221195)) (node (lf 16174817457) (lf 1130514568285077542) (lf 16174817457) (lf 16174817457)) (lf 66526963769417) (lf 3473749)) (node (node (lf 117110136283269) (lf 8043645209526441345082) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094124077) (lf 8191020976244990836744) (lf 4094124077) (lf 4094124077)) (lf 15906414757) (lf 7084360455804573614104)) (node (node (lf 1286173) (lf 1117004865827848268) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 7674521155976508391444) (lf 57729259986953) (lf 57729259986953)) (lf 1728691) (lf 100066027552796)) (node (node (lf 1324087979878400006) (lf 936825696562053132) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 131956429430988) (lf 972886378143219782) (lf 131956429430988) (lf 131956429430988)) (lf 3227925) (lf 1116987273641803820)))) (node (node (node (node (lf 548883) (lf 8855274923874838855732) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1130511268676403222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12544308436063486623764) (lf 3211559)) (node (node (lf 647179) (lf 8855301946572114755638) (lf 647179) (lf 647179)) (node (lf 99517816152213) (lf 138000521297968) (lf 99517816152213) (lf 99517816152213)) (lf 12765696389844703002698) (lf 3359083)) (node (node (lf 1253401) (lf 112163071557696) (lf 1253401) (lf 1253401)) (node (lf 35738356260897) (lf 909801898499457032) (lf 35738356260897) (lf 35738356260897)) (lf 109412288176133265261412394) (lf 963853888912949272)) (node (node (lf 1564823) (lf 1080983764853407834) (lf 1564823) (lf 1564823)) (node (lf 119860459299010) (lf 7674737328758622568468) (lf 119860459299010) (lf 119860459299010)) (lf 16712122584) (lf 7527082324569524437036))) (node (node (node (lf 2483134469) (lf 98963160629300) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1130517866014703642) (lf 97318390292621) (lf 97318390292621)) (lf 48934106488855) (lf 3277113)) (node (node (lf 1812127763) (lf 9150503894947532996662) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1130525565549002822) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832738461) (lf 3375485)) (node (node (lf 84122774184073) (lf 13690830920) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 7453151215494289850380) (lf 14161584323) (lf 14161584323)) (lf 1648379043718479918) (lf 131951596797976)) (node (node (lf 15100813465) (lf 1130485978969063432) (lf 15100813465) (lf 15100813465)) (node (lf 112713566560397) (lf 8191291199919214952470) (lf 112713566560397) (lf 112713566560397)) (lf 3187075) (lf 100067101294636))) (node (node (node (lf 581639) (lf 8855401024664405458996) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1130494776941264932) (lf 7449468967) (lf 7449468967)) (lf 66526426882133) (lf 3490121)) (node (node (lf 83418980732527781374738436) (lf 1008906379203444790) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 5903588682303826657288) (lf 34638710399003) (lf 34638710399003)) (lf 1585320401457315872) (lf 12885426187)) (node (node (lf 10404369013426366930954) (lf 136347495776328) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12027664488512300269574) (lf 7010483400919983849484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 958547) (lf 8264952078723155656732)) (node (node (lf 1351717) (lf 1130484879725854732) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 792726999885283370) (lf 6375989319) (lf 6375989319)) (lf 3178765) (lf 8855355984270085161004))) (node (node (node (lf 42334217674757) (lf 136351522422836) (lf 42334217674757) (lf 42334217674757)) (node (lf 12282405043) (lf 1130534359494672422) (lf 12282405043) (lf 12282405043)) (lf 123709622509781) (lf 3424599)) (node (node (lf 7822230220957683957892) (lf 102261695512634) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 7969669054559328321544) (lf 4094074925) (lf 4094074925)) (lf 15839297700) (lf 810731502924365848)) (node (node (lf 18143888187405) (lf 8265105231896812109908) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 7305604288900155785236) (lf 57730333745221) (lf 57730333745221)) (lf 958517) (lf 8043645193033766928412)) (node (node (lf 1499303) (lf 1130485979774369812) (lf 1499303) (lf 1499303)) (node (lf 1728595) (lf 8191327260602071187536) (lf 1728595) (lf 1728595)) (lf 3293463) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 7527136372163099492404) (lf 1335429) (lf 1335429)) (node (lf 11544125602) (lf 1130522263792844822) (lf 11544125602) (lf 11544125602)) (lf 117112149942421) (lf 3326247)) (node (node (lf 2214731789) (lf 954863182198407222) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 1130514569895690302) (lf 1499191) (lf 1499191)) (lf 9224371956933029675162) (lf 3408241)) (node (node (lf 18143619768329) (lf 117660629778496) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477601) (lf 972852293282758664) (lf 4362477601) (lf 4362477601)) (lf 7315742797) (lf 10201137176)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (node (lf 14631395522) (lf 7674755343157132083220) (lf 14631395522) (lf 14631395522)) (lf 1007707) (lf 8855247897879028072492))) (node (node (node (lf 10000343173) (lf 8043699249423435006004) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 1130493677161185312) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 122610110881991) (lf 3244351)) (node (node (lf 14161191059) (lf 954863183674900534) (lf 14161191059) (lf 14161191059)) (node (lf 3691421721) (lf 1130522267282505802) (lf 3691421721) (lf 3691421721)) (lf 52232909938767) (lf 3473789)) (node (node (lf 88520954912905) (lf 14227767368) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 666609717644263436) (lf 46734412161093) (lf 46734412161093)) (lf 62129856716849) (lf 7084324429206577840156)) (node (node (lf 123708011454621) (lf 1130494775062216712) (lf 123708011454621) (lf 123708011454621)) (node (lf 130306155323533) (lf 7305631313796454940698) (lf 130306155323533) (lf 130306155323533)) (lf 3285391) (lf 837764095804915756))) (node (node (node (lf 9739988966106397196292) (lf 981883681927544884) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 1130514568150859812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426882121) (lf 3440973)) (node (node (lf 117110136283283) (lf 1080963973644107830) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 630578721601978376) (lf 105015911211163) (lf 105015911211163)) (lf 123710025179345) (lf 702645109585575960)) (node (node (lf 102814874558611) (lf 16643981384) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166964805) (lf 738667311682322444) (lf 48933166964805) (lf 48933166964805)) (lf 811091) (lf 6863008536317934354460)) (node (node (lf 12148056227) (lf 1130493675819008012) (lf 12148056227) (lf 12148056227)) (node (lf 53331750412361) (lf 891820485338775620) (lf 53331750412361) (lf 53331750412361)) (lf 3293453) (lf 9150548925446248644652))) (node (node (node (lf 81000834017446539126980612) (lf 7896044233139708969014) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 1130512369530224682) (lf 12550856883) (lf 12550856883)) (lf 136904298930389) (lf 3473755)) (node (node (lf 10256632912558071889926) (lf 8265105217603160948794) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356244535) (lf 7674566185375712411656) (lf 35738356244535) (lf 35738356244535)) (lf 16577519783) (lf 819738699897421848)) (node (node (lf 720662262378037388) (lf 9150593983432754987092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852041) (lf 8191048004439824875540) (lf 48933703852041) (lf 48933703852041)) (lf 7986667575) (lf 981870486714122268)) (node (node (lf 11879637129) (lf 1130496974890811412) (lf 11879637129) (lf 11879637129)) (lf 14430150867) (lf 3244315) (lf 7527091336166825705524))))) (node (node (node (node (node (lf 286725) (lf 9150404814656219037748) (lf 286725) (lf 286725)) (node (lf 11812503688) (lf 1130488178931875862) (lf 11812503688) (lf 11812503688)) (lf 14430134467) (lf 3522845)) (node (node (lf 112161730035853) (lf 102266795671606) (lf 112161730035853) (lf 112161730035853)) (node (lf 6863008549520194945170) (lf 138000118644778) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1008925627905638552) (lf 3375457)) (node (node (lf 100615582834835) (lf 119859250413626) (lf 100615582834835) (lf 100615582834835)) (node (lf 1432179870104240174) (lf 7969876220142187741192) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 66528037642313) (lf 9150404799263056248856)) (node (node (lf 1319067) (lf 119861129461846) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 7674566191972782178324) (lf 1663051) (lf 1663051)) (lf 2023607) (lf 9150593952646429409308))) (node (node (node (lf 106663500726404) (lf 9150449850652492824628) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055131685) (lf 1130493676758532122) (lf 26941055131685) (lf 26941055131685)) (lf 990910679573217428) (lf 3178801)) (node (node (lf 5435957257) (lf 1080963973643829302) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1130534361105285182) (lf 34638307581975) (lf 34638307581975)) (lf 14832853197) (lf 3408249)) (node (node (lf 5972893719) (lf 123158187999296) (lf 5972893719) (lf 5972893719)) (node (lf 12953452704) (lf 6051198665889813790732) (lf 12953452704) (lf 12953452704)) (lf 1974509) (lf 8265105198911463276568)) (node (node (lf 10625756967207516209168) (lf 16643981418) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535388872717) (lf 936830093333495828) (lf 44535388872717) (lf 44535388872717)) (lf 892989) (lf 819749695013699628))) (node (node (node (lf 13221601413) (lf 112162266251316) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1130512368859136032) (lf 3288719399) (lf 3288719399)) (lf 9076798002144061571270) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 9150548930943806783542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362510361) (lf 138002668781648) (lf 4362510361) (lf 4362510361)) (lf 15101321431) (lf 837764092583575559)) (node (node (lf 972861642219094152) (lf 119853881704520) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13758931077) (lf 6125012663782550487052) (lf 13758931077) (lf 13758931077)) (lf 132507191877809) (lf 9150359765465805717532)) (node (node (lf 2886000675) (lf 1130512367248523272) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 7674737335355692335136) (lf 5436465227) (lf 5436465227)) (lf 3514795) (lf 8043645201829859950636))) (node (node (node (lf 10268778629) (lf 9150593965840568942644) (lf 10268778629) (lf 10268778629)) (node (lf 12953460909) (lf 1130507971215212582) (lf 12953460909) (lf 12953460909)) (lf 66526426865737) (lf 3375445)) (node (node (lf 117110136316053) (lf 136351656640566) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227823600260169882) (lf 7453151213295266594824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976714698912) (lf 6641602569237720039448)) (node (node (lf 14698373275) (lf 9150593979034708475980) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453641) (lf 5682272796012252938260) (lf 44535120453641) (lf 44535120453641)) (lf 2023603) (lf 819740901202378780)) (node (node (lf 1368103) (lf 1130512367516958732) (lf 1368103) (lf 1368103)) (node (lf 101553310987325458780586000) (lf 7969930297422576746566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293455) (lf 1008900881645305900)))) (node (node (node (node (lf 286731) (lf 8043618184630142189620) (lf 286731) (lf 286731)) (node (lf 58827026571307) (lf 1130496975025029142) (lf 58827026571307) (lf 58827026571307)) (lf 8043744303020015894674) (lf 3277089)) (node (node (lf 385041) (lf 8043645207327418089526) (lf 385041) (lf 385041)) (node (lf 4094074901) (lf 1130514568956166192) (lf 4094074901) (lf 4094074901)) (lf 1794139) (lf 3514795)) (node (node (lf 118209782145171) (lf 1008911876090298432) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575611) (lf 8191246156226359771144) (lf 12953575611) (lf 12953575611)) (lf 61030076801099) (lf 9150449835259330035736)) (node (node (lf 1269911) (lf 131955757547606) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 7453367392674450538516) (lf 58829979639883) (lf 58829979639883)) (lf 13872496543863466164312) (lf 6862999537914772619308))) (node (node (node (lf 2483101701) (lf 963869282075738164) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1130507970409906202) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3309873)) (node (node (lf 1204243) (lf 8265060179407863906358) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 1130534361507938372) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101304989) (lf 3506553)) (node (node (lf 2214797321) (lf 131954281152576) (lf 2214797321) (lf 2214797321)) (node (lf 5033746499) (lf 7010429357724455305228) (lf 5033746499) (lf 5033746499)) (lf 1957999) (lf 119856968712216)) (node (node (lf 12953329821) (lf 138001460928574) (lf 12953329821) (lf 12953329821)) (node (lf 12249124497688531337228) (lf 7674728322658879438870) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1941725) (lf 8264961094718503436332))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1130525562998865952) (lf 4228243499) (lf 4228243499)) (lf 1777753) (lf 3293511)) (node (node (lf 46732801155093) (lf 8855419040162426601526) (lf 46732801155093) (lf 46732801155093)) (node (lf 1405158271735988248) (lf 1130534363252768862) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 53332689952801) (lf 12214255623)) (node (node (lf 50031738724379) (lf 1117015860944044104) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 7969687071156861091852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506990543024) (lf 7084360458003596869660)) (node (node (lf 11476983971) (lf 1130525561388253192) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 972865487422292000) (lf 5302214727) (lf 5302214727)) (lf 3260681) (lf 11543314476))) (node (node (node (lf 352267) (lf 12080463924) (lf 352267) (lf 352267)) (node (lf 131954281685164) (lf 1130517866820010022) (lf 131954281685164) (lf 131954281685164)) (lf 53332287234073) (lf 3490133)) (node (node (lf 6641530511650192507012) (lf 864793390150582330) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124061) (lf 666607518621007880) (lf 4094124061) (lf 4094124061)) (lf 1933508) (lf 810731500642664472)) (node (node (lf 18143888236565) (lf 13691076684) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852101) (lf 675621314945531924) (lf 48933703852101) (lf 48933703852101)) (lf 137455463973042) (lf 837755297430192156)) (node (node (lf 1324087980348203014) (lf 1130525561656688652) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15034097868) (lf 999907975907491910) (lf 15034097868) (lf 15034097868)) (lf 3162391) (lf 11543593004)))) (node (node (node (node (lf 548899) (lf 9150422829054728552500) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1130512368188047382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12544308434414017740820) (lf 3227943)) (node (node (lf 647215) (lf 9150449851752004452406) (lf 647215) (lf 647215)) (node (lf 12148162724) (lf 1130534360165761072) (lf 12148162724) (lf 12148162724)) (lf 12765696389844703002650) (lf 3457387)) (node (node (lf 18143619768341) (lf 8265096213702441074752) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592305) (lf 7969930263337716285448) (lf 4362592305) (lf 4362592305)) (lf 109412288167125515646877738) (lf 1008889885857742872)) (node (node (lf 1826967) (lf 1117012562409242714) (lf 1826967) (lf 1826967)) (node (lf 13691871426) (lf 7969885233938512265236) (lf 13691871426) (lf 13691871426)) (lf 2040024) (lf 8043591158634331406380))) (node (node (node (lf 2483200005) (lf 1080962874132201524) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1130522264061280282) (lf 95119232770189) (lf 95119232770189)) (lf 52232641372183) (lf 3309881)) (node (node (lf 10134659219) (lf 112162400469046) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 138001997692998) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826911) (lf 3391869)) (node (node (lf 119307280507029) (lf 963886874261880904) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624729795) (lf 7674512144379207122956) (lf 13624729795) (lf 13624729795)) (lf 1966319) (lf 136349643374616)) (node (node (lf 15101075617) (lf 1130488177992351752) (lf 15101075617) (lf 15101075617)) (node (lf 121510062301381) (lf 6125039693076896153626) (lf 121510062301381) (lf 121510062301381)) (lf 3219847) (lf 7084387488397454164012))) (node (node (node (lf 1122313) (lf 9150548929844295155764) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1130496975964553252) (lf 7449600047) (lf 7449600047)) (lf 53332287348809) (lf 3260747)) (node (node (lf 86321931657363) (lf 8855446061760190873654) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 7231754255613330292744) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457250336) (lf 1008923970718318603)) (node (node (lf 10404369013426299748362) (lf 868424) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14430036163) (lf 7305631306099873546252) (lf 14430036163) (lf 14430036163)) (lf 1007735) (lf 8855247889082935050268)) (node (node (lf 1315075282931302404) (lf 1130485979237498892) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449731143) (lf 7969849220534656024624) (lf 7449731143) (lf 7449731143)) (lf 3195149) (lf 9150503889449974857772))) (node (node (node (lf 42334217805837) (lf 7084387493895012302902) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 1130500274902138922) (lf 12550840499) (lf 12550840499)) (lf 136903762043093) (lf 3359067)) (node (node (lf 7822230220957885309060) (lf 12482838586) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 5903651732698609958920) (lf 4094074909) (lf 4094074909)) (lf 15839297700) (lf 9150395792063801491480)) (node (node (lf 10478020865789331144716) (lf 9150548947436481200212) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933166948361) (lf 7453178241490100633620) (lf 48933166948361) (lf 48933166948361)) (lf 2023543) (lf 9150449837458353291292)) (node (node (lf 12282290339) (lf 1130491477332590612) (lf 12282290339) (lf 12282290339)) (node (lf 5839167571) (lf 972891875701358672) (lf 5839167571) (lf 5839167571)) (lf 3326231) (lf 6863008549512073887796)))) (node (node (node (node (lf 1597573) (lf 7822284277342989189172) (lf 1597573) (lf 1597573)) (node (lf 12483657899) (lf 1130525562327777302) (lf 12483657899) (lf 12483657899)) (lf 121510599237829) (lf 3162411)) (node (node (lf 3288473613) (lf 963870381587365942) (lf 3288473613) (lf 3288473613)) (node (lf 4228309031) (lf 1130517868430622782) (lf 4228309031) (lf 4228309031)) (lf 9224371956933029609626) (lf 3457393)) (node (node (lf 2214797335) (lf 8265123235300205346880) (lf 2214797335) (lf 2214797335)) (node (lf 106115624206496) (lf 999873891047030792) (lf 106115624206496) (lf 106115624206496)) (lf 7315742765) (lf 112160387203096)) (node (node (lf 53328528777241) (lf 9150666047623862812768) (lf 53328528777241) (lf 53328528777241)) (node (lf 1679437) (lf 7969903248337021779988) (lf 1679437) (lf 1679437)) (lf 1007675) (lf 9150395803058917769260))) (node (node (node (lf 11074084997) (lf 8265060178308352278580) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 1130494776672829472) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122610110881943) (lf 3277119)) (node (node (lf 10403111059) (lf 8855392018564662329398) (lf 10403111059) (lf 10403111059)) (node (lf 8120623157) (lf 1130525565817438282) (lf 8120623157) (lf 8120623157)) (lf 1576312652513886286) (lf 3506557)) (node (node (lf 119307280490633) (lf 1008923970718318664) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747289283) (lf 8781316788803793485836) (lf 117111747289283) (lf 117111747289283)) (lf 62129454063665) (lf 774704902646890524)) (node (node (lf 123708011454617) (lf 1130496974085505032) (lf 123708011454617) (lf 123708011454617)) (node (lf 8707854109071898132676) (lf 7674566195271317061658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293443) (lf 8855274919476792344620))) (node (node (node (lf 79791760533807327459983364) (lf 8855419039062914973748) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124826914795126800) (lf 1130525563267301412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526426882073) (lf 3457357)) (node (node (lf 86321931657349) (lf 1116992771199942710) (lf 86321931657349) (lf 86321931657349)) (node (lf 1126004372998078634) (lf 5534689829625983565832) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123709890961617) (lf 7526974227183351070744)) (node (node (lf 120407060603027) (lf 117661435084876) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259987013) (lf 765688909446594572) (lf 57729259987013) (lf 57729259987013)) (lf 679987) (lf 7084369465202851627036)) (node (node (lf 1417381) (lf 1130494775330652172) (lf 1417381) (lf 1417381)) (node (lf 53331750395977) (lf 7969930296323065118788) (lf 53331750395977) (lf 53331750395977)) (lf 3162383) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 8043618185729653817398) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 1130514568553513002) (lf 12282388643) (lf 12282388643)) (lf 123709622493337) (lf 3490139)) (node (node (lf 10256777027746147745798) (lf 117660227125306) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738356244527) (lf 720650714149552136) (lf 35738356244527) (lf 35738356244527)) (lf 16510730438) (lf 7822239225953552613400)) (node (node (lf 990879889489084564) (lf 123159530176596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729796874249) (lf 6125039689778361270292) (lf 57729796874249) (lf 57729796874249)) (lf 2040055) (lf 1008892084880998428)) (node (node (lf 11879620745) (lf 1130500273425743892) (lf 11879620745) (lf 11879620745)) (lf 14698586323) (lf 3277083) (lf 7822239241346715402292))))) (node (node (node (node (node (lf 548869) (lf 100067638165556) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1130491477466808342) (lf 1400875) (lf 1400875)) (lf 14430134419) (lf 3178785)) (node (node (lf 918828892453707908) (lf 864791188845625398) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 1130534359763107882) (lf 1482805) (lf 1482805)) (lf 1117012018962530456) (lf 3408225)) (node (node (lf 118207768879251) (lf 12483117114) (lf 118207768879251) (lf 118207768879251)) (node (lf 1432179870104207406) (lf 882780300735184904) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 197919610052680) (lf 100065759117336)) (node (node (lf 1319063) (lf 9150593984532266614870) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 7969714097152671875092) (lf 50033081294923) (lf 50033081294923)) (lf 16577650871) (lf 10469851164))) (node (node (node (lf 1089541) (lf 105565196386356) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1130494776270176282) (lf 26941055131661) (lf 26941055131661)) (lf 972894631594852500) (lf 3211569)) (node (node (lf 3288604689) (lf 1116992771199664182) (lf 3288604689) (lf 3288604689)) (node (lf 65425170161687) (lf 1130512371275055172) (lf 65425170161687) (lf 65425170161687)) (lf 14832853149) (lf 3424633)) (node (node (lf 18143619751945) (lf 1116998268758081600) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 16175177933) (lf 117657945423896)) (node (node (lf 10625756967207516176400) (lf 136355548954736) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 12249124497688531386436) (lf 972858890352525332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1711434936395595836) (lf 7527091331768779194412))) (node (node (node (lf 11074183301) (lf 8265096207105371308084) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1130514567882424352) (lf 4228259887) (lf 4228259887)) (lf 9076798002144061571222) (lf 3211591)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 8120705077) (lf 1130534362313244752) (lf 8120705077) (lf 8120705077)) (lf 123160269373654) (lf 864785690750451719)) (node (node (lf 972865490711134344) (lf 1080983764853276744) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14295801989) (lf 7010456379322219577356) (lf 14295801989) (lf 14295801989)) (lf 132507057660081) (lf 94568469331996)) (node (node (lf 11208532131) (lf 1130514566271811592) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 891800694129475616) (lf 5436465223) (lf 5436465223)) (lf 3178761) (lf 9150449846254446313516))) (node (node (node (lf 10201669764) (lf 123157382692916) (lf 10201669764) (lf 10201669764)) (node (lf 16174686381) (lf 1130511269750145062) (lf 16174686381) (lf 16174686381)) (lf 48933972287513) (lf 3391829)) (node (node (lf 117108525670533) (lf 864793387868880954) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575931) (lf 7674512142180183867400) (lf 4362575931) (lf 4362575931)) (lf 1013431976446263456) (lf 94568200896536)) (node (node (lf 120409073868947) (lf 123158993305676) (lf 120409073868947) (lf 120409073868947)) (node (lf 57730333745223) (lf 5903633724897170210836) (lf 57730333745223) (lf 57730333745223)) (lf 2056403) (lf 8855256896282189807644)) (node (node (lf 10846928735012479320070) (lf 1130514566540247052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298454544) (lf 8191291226307494019142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326223) (lf 9150593961442522431532)))) (node (node (node (node (lf 548875) (lf 8264979113515059462196) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 1130500273559961622) (lf 58827831877675) (lf 58827831877675)) (lf 1744981) (lf 3195173)) (node (node (lf 647185) (lf 8265006136212335362102) (lf 647185) (lf 647185)) (node (lf 3557072917) (lf 1130517867491098672) (lf 3557072917) (lf 3557072917)) (lf 52232909840411) (lf 3309929)) (node (node (lf 14429905047) (lf 1116998268757803072) (lf 14429905047) (lf 14429905047)) (node (lf 105565935583414) (lf 891787499989942280) (lf 105565935583414) (lf 105565935583414)) (lf 61030076604459) (lf 105563317338136)) (node (node (lf 1564827) (lf 136353804124246) (lf 1564827) (lf 1564827)) (node (lf 58829979607107) (lf 7674728321559367811092) (lf 58829979607107) (lf 58829979607107)) (lf 16712122584) (lf 7084360466799689891884))) (node (node (node (lf 4630585349) (lf 981883680853655604) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 1130512368456482842) (lf 33538393350157) (lf 33538393350157)) (lf 52232775721031) (lf 3424565)) (node (node (lf 1543675923) (lf 918834386655871030) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 1130514570432561222) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832804045) (lf 3187075)) (node (node (lf 48930482233353) (lf 136352327729216) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 7231790286609372577804) (lf 13356277955) (lf 13356277955)) (lf 62129856929871) (lf 9150593950447406153752)) (node (node (lf 15100813469) (lf 1130480481410842632) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082885) (lf 7674755344256643710998) (lf 114912724082885) (lf 114912724082885)) (lf 16779149532) (lf 819749697295401004))) (node (node (node (lf 188423) (lf 8265105214304626065460) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 137999447556128) (lf 7449468971) (lf 7449468971)) (lf 53332287348821) (lf 3342663)) (node (node (lf 46732801187861) (lf 9150566945342316298294) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058732671000) (lf 5460866824533992112136) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 53332287299617) (lf 12214255627)) (node (node (lf 10404224881745549475850) (lf 15033172040) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12027628456416746422278) (lf 6125039685380314759180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 974965) (lf 810733699665920028)) (node (node (lf 12013854883) (lf 137997836943368) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 765702103586127908) (lf 6375989323) (lf 6375989323)) (lf 3293449) (lf 8265060173910305767468))) (node (node (node (lf 614411) (lf 9150666023434607001652) (lf 614411) (lf 614411)) (node (lf 3691421747) (lf 1130525563401519142) (lf 3691421747) (lf 3691421747)) (lf 66526963769369) (lf 3539285)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 5682272789415183171592) (lf 4362575925) (lf 4362575925)) (lf 1933476) (lf 7896017195049270280216)) (node (node (lf 18143888236557) (lf 9150666036628746534988) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874309) (lf 6125012668180596998164) (lf 57729796874309) (lf 57729796874309)) (lf 991349) (lf 7527109337371195686940)) (node (node (lf 10846928735012479320070) (lf 137998105378828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16107839692) (lf 7969930299621600002122) (lf 16107839692) (lf 16107839692)) (lf 3227927) (lf 9150666019036560490540)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266661453876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1130514567211335702) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12544308436063486509076) (lf 3260711)) (node (node (lf 9961593105863934033926) (lf 105565330604086) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12148162708) (lf 1130511271360757822) (lf 12148162708) (lf 12148162708)) (lf 12765696388194831515674) (lf 3162479)) (node (node (lf 13745439023113) (lf 9150539929242110165056) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592289) (lf 8191291192222633558024) (lf 4362592289) (lf 4362592289)) (lf 1941613) (lf 83569997840408)) (node (node (lf 1827007) (lf 14630600794) (lf 1827007) (lf 1827007)) (node (lf 14631403723) (lf 8191246162823429537812) (lf 14631403723) (lf 14631403723)) (lf 2056315) (lf 8264952087519248678956))) (node (node (node (lf 4630814725) (lf 1116991671688036404) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1130525562596212762) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151126) (lf 3359035)) (node (node (lf 10403094675) (lf 8043735279319965663286) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1130534361642156102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332690034775) (lf 3416479)) (node (node (lf 88520954929289) (lf 1008922871206674504) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 7969660049559096819724) (lf 14161633475) (lf 14161633475)) (lf 1974385) (lf 6641602571436743295004)) (node (node (lf 106113677893785) (lf 1130491476527284232) (lf 106113677893785) (lf 106113677893785)) (node (lf 130306155323589) (lf 6493974574551758274586) (lf 130306155323589) (lf 130306155323589)) (lf 3227907) (lf 837764093523214380))) (node (node (node (lf 13745036271621) (lf 117659824472116) (lf 13745036271621) (lf 13745036271621)) (node (lf 1450033) (lf 1130500274499485732) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 3342667)) (node (node (lf 117108257235091) (lf 9150593966940080570422) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 7453115184498247565320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585320401054597152) (lf 6346382606463792283672)) (node (node (lf 12550643867) (lf 1117024657037197384) (lf 12550643867) (lf 12550643867)) (node (lf 14362927298) (lf 7674566187574735667212) (lf 14362927298) (lf 14362927298)) (lf 974931) (lf 9150395794262824747036)) (node (node (lf 1315079680977813508) (lf 1130488178260787212) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7449862223) (lf 7674737355146901635140) (lf 7449862223) (lf 7449862223)) (lf 3244301) (lf 112161729380396))) (node (node (node (lf 80999653353768227677749252) (lf 7527109351664846848054) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 1130507971483648042) (lf 12148170915) (lf 12148170915)) (lf 119311441764505) (lf 3391835)) (node (node (lf 1237015) (lf 8043699252721969889338) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 693629116385280008) (lf 4094009373) (lf 4094009373)) (lf 16577847463) (lf 98966247473176)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 7674539170375017906196) (lf 57729259970569) (lf 57729259970569)) (lf 8121147479) (lf 105563585773596)) (node (node (lf 11879637157) (lf 1130493676355878932) (lf 11879637157) (lf 11879637157)) (node (lf 6107603027) (lf 999913473465630800) (lf 6107603027) (lf 6107603027)) (lf 3162395) (lf 7084369478396991160372)))) (node (node (node (node (lf 1335443) (lf 8043645206227906461748) (lf 1335443) (lf 1335443)) (node (lf 102266125508770) (lf 137998776467478) (lf 102266125508770) (lf 102266125508770)) (lf 119311307415701) (lf 3195179)) (node (node (lf 5435957261) (lf 981884780365283382) (lf 5435957261) (lf 5435957261)) (node (lf 4228309015) (lf 1130522266477199422) (lf 4228309015) (lf 4228309015)) (lf 9224362949183415074970) (lf 3482023)) (node (node (lf 48930482233367) (lf 9150566950839874437184) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953567408) (lf 5534689831825006821388) (lf 12953567408) (lf 12953567408)) (lf 7584194637) (lf 8265096191712208519192)) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535388921925) (lf 909808495569223700) (lf 44535388921925) (lf 44535388921925)) (lf 2056411) (lf 98967589650476))) (node (node (node (lf 13221568645) (lf 918833287144243252) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1130496975696117792) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 135804250415303) (lf 3309887)) (node (node (lf 12013723795) (lf 9150539923744552026166) (lf 12013723795) (lf 12013723795)) (node (lf 4362526745) (lf 138002266128458) (lf 4362526745) (lf 4362526745)) (lf 1576312102422495310) (lf 3539325)) (node (node (lf 119307817394313) (lf 117654858416200) (lf 119307817394313) (lf 119307817394313)) (node (lf 13758931139) (lf 7231799293808627335180) (lf 13758931139) (lf 13758931139)) (lf 13577312605488510992464) (lf 8043555121041219354652)) (node (node (lf 1335331) (lf 1130500272620437512) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 7969714100451206758426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3318163) (lf 9150422824656682041388))) (node (node (node (lf 9740205138888510980100) (lf 119858847760436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494649641645491191824) (lf 1130534359360454692) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 53332287332425) (lf 3490125)) (node (node (lf 99516339658901) (lf 12214681654) (lf 99516339658901) (lf 99516339658901)) (node (lf 1126004372998078618) (lf 5682263782215928414216) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123709890896033) (lf 7895909108658213191704)) (node (node (lf 120409073885339) (lf 9150566957436944203852) (lf 120409073885339) (lf 120409073885339)) (node (lf 40136939708425) (lf 792710507210866700) (lf 40136939708425) (lf 40136939708425)) (lf 111830139851395718072385586) (lf 819740898920677404)) (node (node (lf 1482917) (lf 1130496974353940492) (lf 1482917) (lf 1482917)) (node (lf 62127843418185) (lf 8191291225207982391364) (lf 62127843418185) (lf 62127843418185)) (lf 3211535) (lf 981879283881033772))) (node (node (node (lf 94568470126724) (lf 837769593363054646) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 1130517867088445482) (lf 12282388627) (lf 12282388627)) (lf 136903762026649) (lf 3244383)) (node (node (lf 10256777044238889312262) (lf 8265123232001670463546) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 35738356211759) (lf 7305793433487435923464) (lf 35738356211759) (lf 35738356211759)) (lf 16510730406) (lf 8264961083723387158552)) (node (node (lf 990879889489084556) (lf 136353669906516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57730333745161) (lf 6493974571253223391252) (lf 57730333745161) (lf 57730333745161)) (lf 16712130775) (lf 112160655638556)) (node (node (lf 11812520100) (lf 1130507970007253012) (lf 11812520100) (lf 11812520100)) (lf 14295916739) (lf 3293467) (lf 8264961099116549947444))))))
set_option maxRecDepth 524288 in
private def p22026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c2cf80fb01fe004405984350b6a326e5178c21146132664ec89d513da275c053804f023a0f5c0598c82992f016c00180fa9903320404b4c9180ee096c2ea86b10c4d323e127806d0b420c94520830f01360aac0cb818f141e2a445158c71823a0f5c0b78c6a8117022c02185bb047e16a42d081970326063c0c48325061e0a6c0fc854918e2281c5078a1f0636323a638cc9107ae0c9463e804f18e229045158a75137e0474059824f0142320a64acc87012d31c60278c7d0492325408e831b191a24b4111853900fe2a140b58c70992b013c51189b70166028c0908c839906025a649c6a30bdd32461928a911596322c647c53912593236053831b189900265038a1d014e0c6c1eb800899170c6c5264c89943e04745274c878bde321635185e09907178c60b80fa9903179412f8c7f8b7e18b230ec007069d0026124859f04b631343128009009e014c2d98a0d142a187461082150a1e285a63ec06b00da28a263dc1791889314e08c86f68fbf1abc2f6408b8b5216ec11d823f032e064c0c781890fbe01b4127808b14ae28245128a3b14ba029c1eb8c53023a31aa629c16b02da01fc02089f6811708fc2dd87df049e01b40c4818f0326065c2d4823b011629045158a0f15220f5c63c89bf0072020c03f816b023a31ac0548c53151d31ae0278c6a98f3013c01680a1023631d602d8c49812e31242e3408b847e16ec3ef81c30312063c0c981970b5208ec112808b0b420c94187829b18e9022e2cf808b014e02ac2da8a4918b2291a63ac24f00da167c63a8a23140e2934059804f07ae16d404b8a470bc230842dc8a450bde10d40804c7586361f223efc189031e064c0cb85a114ea28a45068a83147e092403580b3009e0f5c05380970bc216e42f7832518ea0c3a2fec6990bf916d6127806d0b3e0f4428787df042a187c2da85df012e029c511848f1499314e1dc84f2987b0c3c52fc189064916ee2d08c52847f16a42d085bb047e30f452f823b18a707341104a5f8b76168463c8c3d0312294411f8a5f05360aac510804f023a314c07d85ed0b66171c0fd89d1005a028402d4c538166063c51c4c3d8b76314c54a85a1032630f463cc265061d314e11f8a5f14e607042dd8223031e28e40358c7918a6029c0c48a5098f32adc0cb8acc98a7091402885a1012e31342f083110b720c3c30a829b03cd08fe11f85bb046a2a1c0368237152a090c0cb8acd156e064c510804f0312294405380970bba16cc312822318a6096a63ac29b023a03ea629c18914a208fc2dd823718a531466268ab718a131a618d825a93e31abc308423f93e216ec639818914a2026c03485a918ea2a1c11f81970326063c5668a21147205bc634811b18f131a60278ab718d2025c12581f714e531e60fe89d098ef1ac42fc4c7593e216ec639818914a2026c03482230b42167c118822114be008c019818f147205bc03b85d30b6617dc0cb819307362b345108ac10166123c0a84c738b52168411e8aad8482280e0e482208b7706242dd46558d5e19122ddc5bb18b62a1c0368a51032e064c0c78acd144228e455b811d140602cc639809b014202a44f889d1158e00e4041839d07620ee45608aad091e0cac0a883910bfa1a6432a4c73809e01b42d08c69012e082c106890698d302cc0278c6898e301b4121831b18df029c0d080971892181a636c5b30b8e016a635c0b3012e31a62ee85df0bc216cc2da85b90c0e17e42f781a302a212dc07e4c6783ce31962f88c638d32185a630c0fb00b6317e2f686af0b8d317630486b10bd1316e2d0821c98b30ec41cb4c578b7e186262ac0970b7e1792629c31b152931460c58acc989f07140f34c4d84b6312e04b862518931abc2ee4c478b3e02ac12d86250b66177404b83c5078e1a722ddc5a10b52167c0cb8193031e062410e8acd144228e4543804f016616ec560839b0e7f0cc427645bb947229445018ab700d616ac2d0859f091e1f7c3dc82110e7e05440bf817d0bf217f402080830b6a16ec1ce85df0caa0e4404b832b01522ab41dc8ac6940705ac0b6816f140627c4622c04100fd2ade2cf83d3079e1a7655b8c211581170e2e1869c988700fc0334c4183e613fa61fc1df052930f62b48561056530ee2578422987311d42c941cf839e15b22e2c5c50d5930be1358c2e986f042c1594c2f83360c9226ac5a709aa30bc35a4c3583960092619c0df04ea0a5a618c4d10cce30be35b8686985b0fec23b84b101c21092615c3f7082519a635486688ceb15f42c846718d8219d2317c6c10ce10b862d082df05c20a0410d457b8d5218ba21bc57b08b203e421b4c298ae211441fa8410984f00640108348984b0b8c611c1c90435308619a839a9617308458a83631615308660e8b1906ce2c2260fc6110d5e1892171c5a105c518e63578638983b0de41b08b0e9837160c1ab413b8276019a60cc64b182f1a642f841cb839615b260ac57f098d304e25583be9823008419980f3052615b2607c13f00cd0f0e25583c2981b16844834c0b938e123c4e64c098b06111a603c331075e0e4a602c59b0716146c24985a70cea300e36086b28a27166c28d838b0a2530061ff8401004914c62978531012d2ffe29082590a852ff62cd84b707f2124a461c51f074d22765fd889d08d6230a5fdc45708b622822c6c56f0b192fe61ef83e312c9) (ReplayFast.packedGroup 6 0x1dc681c16b02d133160c781851486046c0508191154201342cf8cc513fe02bc07e84351532308454d806f1a030f3c04b4cc5831e061452180a103222a84026859f0b4205dc05b89e302d201a40b58097079e0f241e98cc5153533fe54482a5141d33f6059806d05aa0a940a78ce7192617ea67dc2d711d9188e2f282130d06188a67cc5a114ae280c53a4cf799ee28e2677c1c919dd33de16a8a868bcf179c1a8864f8c82193a119c5a104660872653cca7012d33d60508185147933ce05880af144e06345054cf194ea0b545444cef8b4208c410f4ca5822e32924d6ccbd0341232e4d688ca99db158466b4ce9809a02646744ceb814202645208a3b00862762674c07700ba32ec2eb4ce7816603ea24ac3f9096e1252671c5e50bb6025c1e483cf07a633145234ce1809a02840d080fb19bf324c3054ca5824e281a615c5690ac20aba11bc6830bb5010e11b80429497188c00b86830b79286e2d386a50d6e1ad24d6c9ad140e04bc4d949ad8246047c4db48cb9436292c08d89ca9003151429a45c58b8a19b233bc6b70ced1a9e35486a68ccf179404b4665945a063450842158d6e199a068c59f0b4203441448665100206344658a891422013c0c28a4303222a8410a8a77044216ec0118a650736091454d806f079e323210ac0a700da090c4d68aa50a6a14dc601821507a62994606c4f9153126b61eb824300da3232493c22114ed232e0c68927119615a42b082b0924f15a42b088dd85620b5e18882d71819232e18f886b8b4221aa400c28901a2232c4008a26919716ec652486b85ae23b2400c2890cca079418f82891456199451685a1124e199451685690ac20abc16b470180a2168462781e7191228a2332c289031e30f451546378c2a079a144c0d1051215a42b085a90b421fb4132830f0326082c1594289981a15a42b085a9051228b43f6826505ae082c15742d791be0bec4944289831a0a2413287ec851324a42b485610562303414482fb11bd0a262b4856105623034508886b0f5e07742cf88cb135a0b9c2b485610b2e0a5452c8801051e0a2416382c505ae237438086370b2611fc360844d11761994615486b8ad2158415082b9058229940fb829510d5335e29a84fe81a303446064ccd8d4618546274927862a23b201dc03b00cd0346493818901a2237c49385690ac2335c2d4820b18f30c94666492781a2338466f8a2c8de716a4105c1f709dd0346670820b0de631e406846f3831e06341508a108bd32a6c1e88aa481a306340c78a11009e088c2b085a114ca1bcc52c81f9038e07dc4e0821f0b222a2466e812114ee028c113805b13c617240bb86b113fe17a405780d105720af449346f3831a063c50882230ad216840e98295030a08745218a77023a08941148a8913c607ec0bb814113fe0a3c379486b8b2221aa63cc18f19c5082e6708223145a316c5148c7d0326082c50282a1145a0a6c2d081891446065c51b8193140a0c3c513832504d607dc0fd8535144a26d411f83d718f1337e0c68cde99c3338467388df19ca0be42b48561055e07dc515831f062a24a2673cce105f624a467282f9063e07dc14e8a2699cb16a42774ce185f2338417d892919c706141904ce1831a0be466fc5690ac20ac446f40d18b3e16840bb89ff01a205ac0b4801900fd05de2cf85a102ed33762cf85a1005200ac4f189ff02ef02dc0bb816899b70ee404146b38d66169a668ca290a1e28c2605cc0b136930f612b85a1187a334466cc5690ac2335e0c982b299ab15842814cd3848609145304cd184ae297c666c5a103e60c3a665c04f199e090c6018ccb156627346668aca999f013c4de8a8514f6333608d836b00c5332e1e983cf138a332c5574cb987a60f3c65c4cbf814e27624fbc9f7022a28224edccbf13b6277a665c59f18420ec450a80291993046c02d4cc78b3e29f46108a7a998b167c1cb83b1073a330e014807899831a8c30a4cbf845a089c52a4cbd8c1632ee35185ca996301ac6584cb994d630845344cb7809e025c6438100996b02cc6584cb38d8218da658c18f144d0ec62cf8c21072e27941d88ab0995f029c05189b6995b10c44c049db844a276a625c6b10ba9300e625825c8d43029c0c58a3c8abf157c2d38c030d4132962d48ca50fd91ae635c85a68087010c03f41338266328a10ac06d00a2071463982150c261ac430f4c85990a1852655c1bb064932a60288c72994f177435785d2994b077411d4ca3807201fa099c5ab0b82019c09b813302f917062d58039007606022dfc64f012e17042f345b38c2218642d985bf0b8e193430e4ca18bc2025a2dcc0970bba17842d985b90b8e192430ec61d00bd327e04b834f0bc23266351864895032a142c58a80991f1864341864c991306fc1104c73838a07a262cc59f18b131c608980668e7716842b4856105660c9418745b5865a0aae21a83528117167c1e883d5151a30845454009847e31c40458189001104ee01d813a801331cc62d85a1064a0c3c14d82ab032e063c0048c8f13c100262d5817f049e01b464c8227013a1cec00483d7009e025c2ee85e10b6616e431285ef04ba16d429c8c88993b30845594c71811631cc62d823f13be06246384c8b8bde03ea638ca75013a01a412485a1064a28fc18782ab032e063c5068a8318e228a239dca4d146e322c0b7873a8b6b)) (q (ReplayFast.packedGroup 6 0xddc3e145d58b56167c2b0856700da01a40378a3f13be29f46638c2118b210d422584e514fe133436a420d8da616ec049861d030a06440c7818d009a083453b8a3f0142046c2eb80970bc2175435180031915175e2dd8a3f0b5615842b38255048e2a1c53a85350a8a13e42728a7f089629ec26684351311175630e81850b7628fc08d80a1009a31b2106c61d02421754049861d031e0134106800319ba03ec1268c94841b1754049861d009a167c2d0820d02d202b463045d5830a01540508caf0132175c520420d830a01541068ce3031e0834108816b0da6024c0a580d1009a025c2f18ce90d32175431e8227041e0c245444211849a090c544420d8da618740a580d1030a06440c7818d009a16ac2b085a10ace08342eb8ce9012e0934127821114862a9429a854509f2139454e844b1532133421a88fa99d3024c30e8185031e0634026859f0ad215842f085e30d461a642f780fb015e332c68682b111a1332e4ec817713e9175e0a580d1030a02840528a4913b231646658a46841b05ac0a580d1009a02642ea820d18e9175604c86d3012618740c7804d00ee175c2ea86a30d6217bc2ef80ff012e10d4126824f153213e455246d38b76024c30e81850322063c0268aa1149a2a0c050806d049a33a404b85dd0bc21abc35186070bde0c5c3694ce98b760644541806d0c3a0614526811b0b3e168417f8abd18420e6c559802106620f1c1ea816915562b0c566816b005e0d7c62c853513da151467482271521024e30e8191031e024c14f8aa085ff0f341e88ab309f22b32049c61d03ca06140c7804d0b3e16840498cf514ca28f408d8645198a33245308c5b0442088c00f802302d20e6c0b58a6b00de0bfc35885d500ee27741198a630632091c62642ff8bbe182404b82ff034133260f28cc50c8a18740c28a3d0236063c5328cf5009a01b41268c74998b00a401589dd02ee27e265cc04d005e0ddc02e46458b3e32e2049c61d030a167c2d085bb0c8a024c1e783d707920f4c55b8cc70a6a13e45578ab5148a2ac41cb839b0762046c1d78545004200a45538a8b02d20ddc113816b19d1191630e8185031e013468486450d5e171c662802d1a2a290c0508cc89a2b0a7c30e4ccb8a1e20045284cc58c3a063c662829f14b133160c7861d0b763454684864b0d3217c432486a30bc2191435785c70ba6052c06881850322063402a85a903ee345c691806f0a1e329429a84f90a6e15341ec829f1486331454480a1041a332a693c5bb0b5214dc2a484f914f62a2c5228a99049a028c692c31904c1345e2cf8561184213f468b85349a470a7c54d4d178b5215342cf8397075e13b2684c61d031e0134684829f0557167c54d8c2107362a6419382aa9a1316ec30e814b01a2063c684850f1a2b0a7c53b4d098c3a063c02685b5194a13e414f8a98994b0a7c552461d83ca052c06881850322063c0c6804d1416281c5088a1d0b7602846828a0d00da093404b85dd0bc21abc35185c70c92329450b850f0c3a2882652c04d0b3e30841cd8a15064e0cc4509835f069d322618b83068c3b013427c8a15143e0dac30e45c9899a0f9a0f2c1850322063c0c6804d0b9232945038a11143a02841288d0503ca342404b85e10d461854365c5a1189e079c6448a0c83cb06340c78ca5142209440c28a07014217242b4856103ca0adc0a580d1009a0c8c50783190d96342a652c18500aa345c6528ce3814232bc5204ca58b9206140c8818d009a167c2d08d1504a23474652811b13ea29340bb80b713b205a4034816b1a4218643418ce29a43168462781e7191228fa68ec04d192e1a0c30c81e7002200146304d178b9206140c8804d0b4234541288d1d1a2e293408d8c970d06186462781e71a3f32245414c97809a173c2f98c969a3b345412885c9030a0134050809913b205dc11989f5147e045c0578c4f1a37319407d4d179a2a09442e4804d1a2e1a6430b81ec9a330f5c55b4d179a2a09442e4818d031e15a42b081e5056e052c0688185009a345c68686cf1a32099c29a88e314a214c4642cc8503d934662d0888518b61ecc1078a3e9a2f17240c6818f0ad215840f282b71a2534562e4818d031e15a42b081e5056e06140c8804d0b3e33745218aa10142046c02d85cd0d3234344684d138b3e2342688ca4718422912686c60d0be201342cf85a1023603ec07f80ad096e05a40b581a29a07025c18385e313e71a6431e46d3809a167c2d0811b01f606840568d028b9317240a580d1030a063c0c6804d140e2844050825113e60c8c67f83190da6342e0c68185140e063c50883190322287468285a1189a088c62d8a0d041e23ba4f9c18d03222874682818f142209440c28a070142052c068804d0b3e168468480970bba1abc2e98d0b13aa00a46868ca513e602dc0b4816b00f201dc1ce8223072e316c50b8a0d0742143c687ca1910022882686c18d1a1627540148191143a34140c78a1104a2061450380a1009a342463a4c6d98da1772685c18d03222874682818f142209440c28a070142013468480970bba1abc2e3817713e600ac093805a9a1301b40348a0d1a0f08cc4ea4d058b3e0f3c1e98a17184228522e4c185031e01342cf85a1054a337452180a10236016c2e385c90d5e1ac42ee85ed0baa3314048824504962a2453b8c5b0466088411189e3003e) (q (ReplayFast.packedGroup 6 0x2a440518d1d022e280444282d5029a2a0c3b58221043a05e40e48240846f0a942d0888500d6094402685a105aa05345418221043a08cc0df822313da079c04c802900ee08dc30c44b9854a094407b804d00aa062c25c88cb0ba6339a25cc18b016601ac026859f0976291425c8a4909b6131c21681010ba717c434c86171a4112e60c5804d014a0f1c25c44bb831601ac026859f184210ec52384c7071a136c52480a50973025c2f086a30c2a348217dca370316288a0d7c2d7054a344c12882f901ee024c25a8199035e024c02686cf097210c421a84bb146a28bc17d80970bc21a8c30a870089731b3c25a80f7012601342cf85610ace231c223844b184228c41e782fb0657025c65b85e100221a8c31b42fb8b3e308404980a30132029451589d7146608cc2708cd107e2151451c41af85f203dc04984b50332344c03580b3049e05343b581ab035e1c1c46c84b7097232dc02c88a8849f168444240f983ca03dc049859f0ad215842d08567144e28f40c4818b056e299453780f9046a123c5358c21073629a42258023086a088453082d511f908d62cf85a11a260bec482420d8b3e248207cc1e5147a062c53780f7031229942b48561056e024c513859f0b42159c1068a6105aa221447789050362123c3858a6b01f2308422588fc841b079451e818b14de03dc0c48a650ad2158415b8093144e167c2d0822100460e6c535848f053e23420f2c0930b42028408d8235032e08345138cb114de0cac0f2829b061e174c53982650c8a168410e8a61049e31ac0b5816d02de27e462289dc8ba709ac29a41e58656079411a820d032e29bc3228cb51962024c513811b014201346738ce10bda17c40b786af0d32277430385e30466069c04b8a61099a093c536880114e50cae11a819b01ee1cea106c2a104190bf602686d2846b079408d80a10126013417e82350bae0cac5168a890166339c67085ed02d605bc35785d313c6171c02e8043005a2962195c2fd046a046c05082511a3908d617e819b01ee024c0cc81e5023602840268a2714ca02cc673832b19c217bc4ee816b02da1a8c4fc863b188a08d4530824d0bf70b5418042fd85420bf211ac223009a08cc11a8a6314a6091c016825b00b616c665d86288657024c513806b03ca046c050804d0b4205bc0d0832b0c1a0b5434c8a610bb20874111802900ed0cae059806b0bf6053a0f2c11b014203dc049804d0b420c440f2829b061e18741528a2d00d623ec2e9892706562a742d88027005200b401789e314b22a5c0408043076633fc54d8245078a312403145b1812628b4059806b02360284026859f00ba171c35785b10bda005c07e8327085a0e6c54d832d06ae2a62195c5d3012628b4059806b033603dc0cc811b014201342cf898900ba171c35785b10bda005c07e8327085a0e6c2638a9b09920caa4c4c027005200bc4f18c61152d0cae0498a2d00d60284026805d0b8e172c35786a30b62182c00b81a3065627fc54b49278b4206fc0e289268ba7066c07b80930332167c4c48a9d0ba62a5c1af837515322a7c21d84db098d26261b2837b18da2a6421d8a9e8ba7024c51680b300d6066c07b819902360284026898901fa17b435785d30c0e27fc0d184c907da0e741dc8cc313c527fe0b6816f13fe278c0208c61877202024c4c59f085a131c26d8a9f0866299c54c48fb8126168414d830f054a28b4059819b01ee066408d80a1009a167c0b589890346182c35185cb0bde23ec07e842d098e31b454e84db153e10cc1ba8c6098db0d941b88c6195322a5c533c32f06ad26262d5819b012605fc2d0829b061e0a9451680b301ee066408d804d0b3e1324263842d01fa17b435785c711f6262454f843b15320d7c1b28a97153a0ee41f649898992133c54e837507da0ee454b48fb823602843e1c04d00c517ee2cf85fb0bf21a8c35885ef0c1203f40d186d5885a1324263461d862216840f2829b061e0bf614f8a6483cb046c05080f7012601340f2820d144e01ac67385ed0be21abc34c85c70bc60bf404b861d14a61b4e016805a8c3b0284026805b004e00a44ee804300fe298c11a8cd28bab00a42ea42fd8b3e15a42b0864514de065c15b8a651a260b5c1c68a6b1842140a106c11b0142024c2eb82fd145618745128cef041a28a230ec11b014201340e08c970d0618640f545d7823602841228d1c85fb013408d82fc8bab05bc03b420d849634720f2c1e50b56066c049817f009a046c10682fd99ce17b435785c70be21a6430b811b0142013402d800503d5083608d80a101263474122824b145608cc51441e58b56066c049817f02d6046c05080f7009a167c513806b0166339c2f685f10bde1abc34c86a30b8e178c2fd814f02a207945358c21072e31641d98a6914da299c1b2802f00b9079603585690ac2123c5378197056e299416b82fd071a025a049c59f0ad215842d0818d031e06440c281e50c3a024c10682b719ea29945378a3d198a33245308c5b0442088c00f802302d20e6c0b58a6b00de175418c8d1314c63434119869913ba176403b45d58236331467a81a119c21834679869913f217640bb807713b9083630e81850322063c0c6859f0b5216ec36985d5041a0f3c1eb83c907a62adc663853509f22ad45228a9915622abc2a28397076231641d78323047a2a2c5538319044e) (ReplayFast.packedGroup 6 0x13425e823d18b209745418a7b14fa065c1e68681180509762d480570a9a16ec25e823d18b213e407c8537012631f402682430b9e065c12e825f063228bc51883cd1901173e02b84f9012616ec63e804d15662af41e68c0284bf090c2d480570a9a16ec25e823d18b213e407c85370336024c63e804d0b3e1684191825d06320b54640825f11d623b43148627071a1a8c3588abf155e172c30f836b0426001402f44bd80ae03e429b819b0b7630f4191868104ba0c643e4425d80ae13e40268aa115462a640ca836b1422097408d862d00c61a0c2e7419d86320b543da40f98336015c2dd80930b56167c2d480f907920f5c1e783d3097a2adc66384f90a9a2abc55a8c59180e0ec40bf823d154e05bc11383770e7903e629b809300ae16ec63e804d033a03e4340c211048e29da322c0971806177435786251a4a29dc1128a58833b015c0cd8c78822f16ec542824301f3025c2ee86af0c4a0c6c13040578126013407c81170326061c12785350a6e1b4c02b8a27147a2994537864500d6028404b85dd0d5e18940ce8d2514c5067608b818700ae28f40508093144e01ac369804d01f229bc32280970bba1abc330824f0a6a14dc2a28a7114da13341be83e680af1b4c1278117030e03e4049804d0b42015c0ce8a37149a01ac050870b11222a4418c85ed037e071434048918a6a167c2b085450a062b0c61083c515791c2e04b85e10d4618542d085f118e6347a340c221150506763698117030e024c026859f0b42067451180a1097a18441108023037e0e6c2f8806f1461184663e8a29038a17c225ec59f079e0f4c64d419d8da6093c29a8117030e01342cf806b033a12ec25e85f1079e0f4c68844bd814602945208545149112ee2d081bf038a12ea0cec06b00ae1b4c1278535009a167c2b085a10142140c1a58c210c2206fc0088005038a088466383cf091e025c2ee85df0bc61abc35886990b8e17e4340805b02a2067425e46118a6e17c40f483c9079e184455c86af0a8a18946928a8c80af1b4c08b8187032603e402b804d0cca290c4938aa100d602842f887018b3e0f3c1e98a9b18422a62369c24f0a6a045c0c985a10da60944122824b14ee1b2c54446d3849e14d408b81930b422994126824714c2298c365c2670439176e13583228bab327455e45318632248225cc06b0be1094e2478a8c849f158427f41e58a1e240208bc0f900ae024c0268a051416287403581171a0a0794506824f1442094c2f880a30132341c507424f80ae024c50280f9143a16840f28a0d14160874682811700d6013429a82370be209141338a0e83cb015c07c8a1d1a0a282c08b8093140a01ac026824b03ca288429a81e90c321a0c2f28097046f028c0528a0f0a8a28620f2c0571416092c07c8a1d1a0a024c502859f03ca285c0f3c48f0a1e265a0f2c117009a167c610839b142a0c9c1988a1306be0d3c32686830c3207a207cc057032a065c508818b140e0c5c07c4179878a025a07cc057032a282c08b81971422094402680f903d1045e2d081bf038a088450640f9809a015c0ca81971422024c5028a0b0316281c05080f900d609442b48561056e186430886830d5e1794312811719fe0c8c130886b0a6e14c429a8a20822f065402b8093140a282c0cb8a1104a2186434186150d4618ec2ed8117141a0b54182411781260654502806b0316281c05085a1043a08cc11185d513a903e603582510b3e168436586190c22185434186af0d461794312863b012e0c0416a8a0d0442087401182230736096c50b8a0f07a20f146874057809a15a42b080f703ca03e408b817905f2094415282b7046e015c31b809903ce062c25c8d2113b2185411986a3147e18ec2fd41e785f203dc0498199054a094402685a1049e0b540d781e7037e07041108cf914aa277c02181ad112d18de1528251024234722ffc59f07a20f54688405783ca03e408b8179054a03dc2b4856105f20adc11b8251009a095c05185d700ae12e42ff8acc89730a9411b82f903160c8c10684b9112117fe03582510b4217fc541861d85aa22122ffc59f0b42088410e802304460e6c62683d11579015e0268251054a028c2eb823700d6024c02b824f0bfe0f5c68145ff8b42314467b82230439175e29a85370bae07b211bc25101261c040d7c6150d4618ec1834179812608dc51681e501f203dc2b48561056e174c0d781788be3025c2f086a30c2a07a22f6c2450a6a14dc0f485d7983e098211bc1e50ba605e407c80930312288c11b85d7048a092c1298a41147e294462d82690a69175e0498a230542015a25dc221147d045e0f28093022e174c25d8a2d0312288a2e9c18b032e290a25dc0f703ca045c0bc831101f215a42b08237056e06be1508927016601342cf81af03ce186434185f3020210d454c8c211536123c46841af8b4209141258253151229dc55281af043908de07c81e50b420624187829b00ae09141258253148228fc5288c5b035f099c29a4057809a02cc0d78a47091e0f3c03580551a42186434185e50b7a17cc2ff809719ce04040a88caf00ae10b421a816b148a33ac0e08357064e005a0d7c59f0b4230841cd8a45004610d41108101147e17c41258c63189d05e655081891499045e07c81e501ee024c2b485610b52168417c8251054a0adc68982d7035e0bec25c8199046e)))) (q (q (ReplayFast.packedGroup 6 0x1342cf842d097e19fc4a586a300b217bc07e42378a6a13e454585451561070e02a8099014a018c1d8820b031606240c380570b7615842d08567060a0bfc2d882d503862af411b8447157610c447e423780c6082c0c5805700aa02640528189060a0ec40e189e7157216ec17f82d50b42138447a83ed07722aa41bb8abe8387018c105818b00ae01540518099014a070c1a985bb05fe062418282d5030e16c42b485610b42123c28782371592048c38481b111ba23b211bc055014a062c561809913da168427088f307da0ee455583771595070e29a84f904a62ac2031c20b031606240c38055014a026402b85bb0b3e168411b80630386096412fc2d5120909662b385610696112c2cf8aa114222a9454e89e3086a316415589808387159c2b0834b0896167c5068a83086a2612031c5670416062c2b081870696112c0c48055014a026405180570b76157c2d8825f05aa018c12c848f03862a42031c06313da316456140638b42018a12cc2591579070e02b85bb00aa0264052820b0316157c0c4825f05aa061c2d880b3046e02340498c7d065a123c566850f038607dc52e425f95422a744f1848f04bd16c61ea89d518b228622afca8313be29fc2478c5914f908de2b3820b031615840c3834b0896062402a80a50146015c2dd859f0b4214d411b855f0b6216e42a28cf10b6a2a422dcc59f0b422a7456182d50b6b10d447c45b180ae16ec02a80a3014a14d42af820b0316062404c8253153a0b542d842538a8a27845488c5904a516c6105818700aa14d411b8567031615841a5844b014a16845618ac5086a0dac478455f94ea151453f420b80aa028c05080570b52082c52041c3809a00b40e18a4b042d14be16a85a1022d0f5650e848f142d0d4e566848f06a5015602b86f300a90d4e2cf869c860b167c54c8aa11842123c54d42ff998e123c54142ab8a1e2a6a153c5ab0b3e16a403f8085003a01141cd83bc84bb013408d80fc84b3159c25a85610696112c2cf85a1120a23f42478435142d03e602b85bb0126022e0688cd11471015602b8093009a0154515808b151206240c98197001229045078a9109f2046c0598a9315160dac1e9843501fa30641a8408b80ae16ec02a8a75012628ac2d585a90b420b5407c808b152a14d427c854d15262a2c1b583d3079a2a44546818b18b229040bf89e102de1db207cc0570b76015453a809314560b542cf85a101f22a2c6108a8d09f22a5408bc50f120d03e604980570b7631f402a8a75049a013404b85e30d3218f404980551456015c2dd8a7505aa03e452085bb14ea093416a8317060903e61a585610b42159c0c3818b141e112c5488063886a23f202ac09300ae16ec63e804d0b3e16a402a80630a6a13e429b854d07b203e4123825d030e062c12c80970bc21a8c32482a7022e2b2c50f85b5086a2afc1a983270735045e1b58116854f024c02b85bb18fa091c02680970bbe1ac42fc8a2f156629ec50a82d501660554601848f044e0ec455742598b5215341ec80570b76024c2cf85a104b228bc5598a7b156a0f3c16a8aaf076231646038227047a2a9c1bb87b684b316a42a680570b76024c2d083d3079a0bec5418acb157a0b541b58c5913da08f412c425d81f2091c03185350b52015c2a684f900aa024c2dd8c7d0b42288c51f8a4f148a0b541b58117079a291c62c823d13b2096611387b6822f01342dc40f980c6015c27c8055012616ec63e804d0ba603e451f8a43149e2914526824303260dac1e98a07012e10d42f340f980aa174c031805709f2024c2dd8c7d009a061c0c48a110d022a8c54c8aa106d610d41e985bf06a1018e02a809300ae16ec63e804d0b3e0024340806301f2015c2dd80090d02015404985a104b2045c12e8a23147e0c8c151c2d511dd045e1e8811684bb024c02b85bb18fa0024340804d012e178c34c863d030e03e4182825d141a0b54502425d8126015c2dd8c7d00121a0402680970bc61a6431e80f9053e0c1a12cc09300ae16ec63e804d14a233dc0c3818b14422b3455b80970bc61a6431e8ca5060103e6026809300ae015400485bb0d020c5407c41178b3e17fc1eb811683cf0a9c151855e822f0f540c585d481f316ec63e859f00c7174c5218a2d154a29dc55081871422079c38080970bc21a8c32482aa80ab0c6c02a80570a6a00240cd832300c603e42dd8681012631f4026859f0b52168412c811714722a1c67b819d11d623b411e8c4d188e0e345638c591581045e04980570b7631f4026811684b3024c02b85bb18fa01345528117989a14bc49440f98a6a03e45528539154503e612c892904b2168447785350126015c2dd8cf7041e14e4542406380ae015429a800903360c8c18d892c80ab16a42a480f90126015c2dd8c7d009a16a427c854d04ba088c02a8243044e04b408b8197159627b40318c590b8e2af435782ff097b177404b411784ba015411382230b52015c2a684f90a6e024c2dd8c7d009a12f40318ab5022e27bc1e68c59157d12f612e8055044e090c2d480570a9a14dc0cd80930b7631f402685c70b961abc35185dd0c52025c6938d25079a278c12fcc591535018e02680631972016c1b58aa7004e336c4f2405580ae13e407c85370b7601545418197032a1a0453b8a0d1a4a16c4667425d8b52015c2a684f901f214dc04985bb18fa) (ReplayFast.packedGroup 6 0x328c053816b19fa281a30ec19d14c6283c67f805118e6319467345d780aa16844dd89bf136e26cc18c82a510e90d4e0ca85d680b3022c19185690ac214d43088195056e08340ce806b0b5616a42d0823d02fe175c16a83530c3a28f402c89dc8c3b014463981c500a2186430a86830d461794310821704260e341138cbf012d0d4e2b48561056e16845318a4119fe0d4c4f045d7833a29d45308a3f141a014418c80a7054a175a2e5c5a9047a01544de85cb137d184604585a90a9a0bee17d82fe8333022c1918a6105f60662127c2d501160674035859f0b52168411e824f044e02743dc86c50f76123c1c68a6f012e071431145f98316177a2e5c0550b4226dc02c89ae8abf178c04b42fb80a2022c191819d00d616842e7855f05aa177c2e5848f149a0c6405388ed071a025c2f186990c7a0bea2efc1531521157e03883d90abe172a2e7c5ab0b52168411e817f0b9e0b542ef85f9091e293402c89ec8bf3167c2d088eb0f720c6411389d88bbf167c2d08a4113c22a440b7848f0ee1173e2cf8a7513be28fc541816f0632123c3b943d580aa167c2d089bd137e26dc60582d50b9d0bfe0a98a6e85f70a742fd42a782a62a0a127c9ed02a7123c2e5413380a201ac0cc82d5038a093c2ef86b10bf2187c1098223194604cc0b58153029e02cc1ea424f849e2a3c5248ac3014e3402127c3c5012e02ac0548a40833316ac272859f14ea28fc5418a7f0632123c266891c811701542b485610b42159c0cc8a2d146226d4513806f00a20944127808b147233bc119821d04420f4451289d70446006c01982a700f6026c17d8a23096a061c60782b7140a28d422382a50862231a153c39d074228cc13383ee849f289c1288051146201bc2d0880114660f1412782330442275c0df86f2849f28c44008a33078a289c02a89b5049e027c05489d7054e288a127c25100a218420ccc24f0b4214d436582ff1536200454e83c514ca249c028806b0baa06640c5869d0be106662ea82ff0c3a200454e8a65153601544e081990ede278c153c039054e06ac03342a78a6a2004153476f878a249c028806b0de7027c2f8461d85fe2a6c4008a9d078a14d403585a1030e1a743658a65124e01442ea85f08b9307f4672435382de1d6a17fc24f19aa01ac2b48561100214d429b82ff14d62afc028825106a60adc50b84bf0b421b2c53e44bf854a168430e435395720d2c0c38195148e1b4c55e8353012e177435786610b920dbc1bc8aa915760cbc220835685ff14d42d086cb0ad2158425f82b70a6a200403585d505fe062c379876f05aa1edc5058a6d147a013c05983c50152025c2ef86b10bf2053c0b582a784ce0a9a3dbc18b053a071402888010b3e16a42d0887f10fa07bc1c686190d06179404b867f03fa13ba3b7c18b00d629fc51f8a61141a0f1405483b180a20a941d846f38b5616a42d083bf02fe1bcc16a87b711220a945368a3d0ede2772448c5a1140e28643b789d48de729fc51f8a6113be28341d0816f054a1d8217fc5690ac212fc15b880119aa0d2c02a85ab0b52159c0cc86f30eda083460582ff0e1600e416a87b7077a0cbc607844706ad1db629a8801035a09a415346f38b5616a43b683bf0de60b5414f87b68de7167c53f8a6113be0bfc1d082a5115512fe29a85a10d960654400818719aa0d2c03585d5185612fc4488a6f038a1bca448c187091e0c8410646f380a206540c38801112229343798ac2897f16ac272859f14fe28fc17f84bf15051dbe0b783a10edd21de2d584e500aa167c2d08c0b139a27244db84cd11fd1ede2cf85a110fe21f41c58876846f0b5411b476d8b5216ac1df859f07aa28644ea83a112c101ee653807a8e130a74384470b891e0f541528a6e8e130a7c50545b98ad2158415b80550b3e16844dd89b31382302c2dc4701999a18ea379c0a90be11b4e55c80a9148d1a7654e80a914851a06247825e8cff01544db80a9139117562ea824d049629922eac5d514ed19560268c748c4f0f3460645e78bce28822ffca8d14ea143c54a421184221a0453a45e78a1e28322eac25114c1174e32a85c68b9f0c6447545cb98560c7c106c235041916fe18c820c8b730b54152887c841716a410545b58b3e26622d8ccdf034d097e2cf85a104bd12fe26689908763321404b43538b3e0f241e285d4860b013404b85dd0d5e171c02f80050be10aae04b8c8701f9096604b85dd0bc21abc35185c70c920174003834c84a72a7426d8a9e847f11cc1a442378a1e21fa105c54d0a69079618c88ec81f301ac07c41c3854a34720cec24704a2298a07cc0b3054a32da04cc2550b42300c111821f037e17c2049c23f1549018e14e8a6a80b3089c0ce40578b3e0e6a02ac09300aa028c04c80a500ae28ac4eb8a3318b2200407c405780aa029404c80a300ae167c2d0820b0312062c03183b1038608dc02c825315422af456682d503c9094e0e1859f0b42241402c805700aa028c0528063046e070c04c83b10416062c0c481870b3e15842b382d514222a9454d850f04a6111c6568a9e84a7082c0c4805700aa028c0528063046e016416a8aa501320ec454d850f13c62a740e1859f09c225141f683b9152e0ddc551405980ae018c0e185bb0b3e29ec02c894b06ae0cbc53c83771509016602b80550b76082c0c58a83030e283405981c3011e)) (q (ReplayFast.packedGroup 6 0x2a6c53282a10266316c1338cec826701bc53285d514ee313c287861901261a0c40085e5153a1a740bc40998132083203ec059031a15a42b082b70b9201f208bc31710ea083c3d140998716026414f88b48133282c5038317053a2222045c04f00a2282a03ec14b01a2063402a859f1376271c4db89b300a2094403782a500fa27441e8850f137a316c6778233044626e44d7809b006601ec1c588d080fb01bc02880550b4220044e4867f078a025c2f086a30c2a07bc0df81c5044226f202cc0550b5201642dd807d145a26d4514808b145607e418f8a2504760c5411287c8811701f402c805503f626d203ec0590b7601542cf85690ac216a403e808b13822a6c53b8099151207e42c8831f14b208ec14a8225022e123c0c58aa0822f1e543f082c70f89026602a8132811701f402c85bb0ac216a4045811705aa02640fc8591063e08ec0f2818b033107962d08a8d0416296a0ccc569052a0b540f281990b422974105c315044a1ed20f2ca910333123c10b409980fa01642dd818b0131045e02c85bb0116084403e8c7d00aa15a42b085a9137a29d453e81f90b220c7c11d8a55052a0c5408b803918f627ec1478825181e2a0208bc59f13be276c04e87ed0f8a1b1c1c68c4c81170164045819903f60b5402a85a1138e045c4e8408b80b20154045805900fa06640fd82d500aa15a42b0820b03ee164414a876d03ca085e2cf85a111d6240c163880c8417015440089c90b56167c2d485a1135e0efc1d088f703cb062c605419980b201542dd81fb137901f602c85bb18fa01f40cc8a9b14ee0794049850f012616ec53b8a8900aa27042d481f90a922a8c52c823b0a7208943f441e59512290c0538055138216ec10884f90c4e2a6402985350a6e07e4322419980fa0c8c02c85bb0b4206645468a4714fa0c641514105820a03120ccc05900fa0c8c0cc85a903f213ba0d7c0a7013627820ccc5bb00aa167c2d089bd137e26dc2e582d503320c6427c88ed11d6082c4e2838b11d2273c1dc88e706ba270a03ec05900aa04cc02c8055011601f402c81fb0b7601544e8852f137901f602c80550266016403e85350a6e13e440085bb18fa167c0d78a7d15721b4c5578abf049a014c1e38363012e17742f086af0d46198432483e70daa0d420d7c05909f220042dd8c7d03f6054e02a89bd0cfe27244e289cf049a0f14029832d06c6327a03ec05900aa01f4099c1fb138101f602c807d00aa022e0fd89c680fb01642dd807d0642022c5268a8305aa0c5c11a408b891e097c2cf8a3f062e248203ec0590b7620040fd8055137a0b5443b405980b2289c0458a2d145615a42b0831f0265018e1c685be80b3022c02c8a9b00c6062c54485a115420c7c03e81af14ed01f62b48561055e123c53280551382167c03e809d13c600e46078a9f0b262a8c2c588cf123e0a8415f8a11026e1caa03ec1c5079e091402884b880c70164532808b15120914028806b1486029c03180930bd2025c2ee86af0c0e189403e831b04c214dc29d8a9d07e213241298131034d01f654d8aa1091e024c54485a90a922a8c29c85b480c72a245218a650636249c05380510bd9016602c818b011615a42b0807d02a62a34157806303cd054e03e808b0ad215842ef815314de04ce1578315053a225a04cc055137a302c12f407d81160c7a02cc059011606742b48561064601f45358a8d148e014418c80a7042e2af40ca82b703ca285a03ec08b064601642b485610b42026425a8195056e04cc10e821300fa28f45208a07054a079e18a889680fb088c2b48561056e0834248819d00d6165c2d0807d0632029c435838d049e143428582371352282c44b81e705a623ba127ca73046f0144626407d8ad2158415b820d0922168453189ab19fe225c18982d7180a2214106814d0ed601f445a41338ad2158415b8323033a1684099824f147a28fc5288a07054a08da127c20d00d60c64053886b071a179c02780970bc61a6431e824f0a1e0794530424f94e62a1c15285fa826716842ff8cf119f5026604581330132177a11ac59f0b4223ac476848f0a1e2b3210bc055138e291c035859f0b42346404b892111de17740a686af0eee181c2e08c710341079615288968133022c191805903ca08d410b82ff0072093c03580a700a206741e880970bba1abc312860702a60c6404c80670226069c69284c9054f14dc1f8409987a201440358ac30a760262127c153159908d602a859f136e302c29841e5864616ac0bf81e5042f054c52641e58632054c0f289ec842716a42d08aad043907960b78776833301542d089d1137a26dc28782d503c904ce045832303320bec2e783d5033a04cc3408a6e80b3022c02c85a1035f08840e481fe80b3022c2b4856100b229ac53e81af030e0adc25f8a16835f29f40e28051151a291c18c80a70bd9016604585690ac216842b38059030e062c15b8213035e0b542dc8039181e163c2238067036206cc106848f0e162b244418bfb10f506be0c58187033a29845418a0d00a2123c1528235035e07b2109c08b054e093c2fc40598a6a14dc045819d00d615a42b085a1064618440ca82b7041a01641a982d50bae00e403381130c3a084c51e86a114160c64692804f11da18b41c68c5484270b540358051038a31cc30c86150d061a8c2f28621042e084c1c68223012e) (q (ReplayFast.packedGroup 6 0x137424542318462072410c466587420e7c59746618b861aaa2e7c5cf0699048e59b8123163d053e059814e8cbf0d4c11d465d815e02cc59042ab809e0aaa32cc04b0049195e2c2856c8ca7325407f42398472020a0e2c30b04f60712328c81705e61f02324c4810b2919160de84a90c65190e0de863e8c830fd422784128c7f0994192463d895216ba07ac4a9084503be2018210803303d400c80ee8c6b0ff4211463389c618c60cb83208c5b14942a64627808a0ecc311c3310691188617f823a8c3f128c1fe84248c3b0ff421442b18b0e0ac2213c3fb084d18660ef82988c2b08d416f849a866713bc276804b06660d22308c3fb0849183e1a184f28c1b16842d746058942167c2d745ff83760c822fdc68709a117e60af82108bef19a420945f184d60c92169c2d30d6517be29285ae8bdb09a419242d98d6609c465982d88bd7286c2c645e984e20b622f3c06f00d20f841d445e587ee12522f1c0510c9a326462b8ca1001a07a22f0c4a504150206022808085ab0b5418443c3872e0e6c19883c28bbf0cb41b585dd869e174c02f45d7805e028c1bb805e8bab12b40c145cf8ba601722e5c29f01f5172615280fa8b83100c25084c103cd16fe21881008b7b0fec21145bb8622025a2a3c5470b5d055624681548b730ca41a645b780960d222dac01900cd068e65e81a28b670a8411945a7865e165e21d83568b1f0cbc1a4453b886a0402298ccbb00bd14be01580968a2b0ccc2b6451180b6317c119450f84760d4c268450d85f608ea285c3f70676104201ec03d00cd0ad608d8232855b0ab42b282b4897f07b4647834e859f162c16744bd80d2324225dc0510be112e60248c10893f014c2d940f984a203e202ac055181512761bd8c1c80bf013402f405b809a016a030c04d00c10176026805c8937166428a44998b321442249c59b0925053e035814e82a301ac0a8415580d605521a7c053069d01de0348076869b014c1a6435180a60d420f5c05103d507be02881ee83d301440f441ed80a207b2080c04f020103f602780fc81ff013c07f439180de0e4203cc06900f1125e1f088c2852315cc14844178ae2105a20ac5710829104e2b88412892b166c24b42d98b3a0b62208c571082112463548672846f1adc11b43e78d6e196200bc6a3002d0f5635185ea87a31abc25e43c18d5e1a5a1c7c6430c610e36321860486a71a3434543138d1a19f217fc68d0cd90bee346865e85cb1a3432942df8d3e1a5216ec69f0cb90b5e34f865085a71b0434942a38c821a42144c6830d1d097e341863484b71a6431942538d321832127c6b10c1d08f635f85a684771af42d342378d6a169a11ac6bb0b4d005e2db8016812f02840268096846702cc07dc04f01f508762cd8494842f15fc61c42138b420b7a108c59f093508362cf849c8417167c24f41e78b3e12620f2c5a105c907162d082dc80c70e1403141af866a0d5a0cec03f181d066602a89ca82f301544e4417780aa271a0a9c055138904ce02a89b4822f01544e740d18072019a04cc5290b5d025e4d6805a8127091c053831904b501ee14e807a811713841f8407d8d0618fa03dc25100a21c042fd40638066018c2d0830f0ac209ac66b406399b200ca02cc6410cad00d635785f6806700cc03e8a8d063e15a42b08059031a0ac450b8d2303ce2a6a019c059030a01bc02c814b0ad215840c682b101a201f418f8063006619945218a89009e00d453285bb03f2084453b8a590a1e08940498627191900d618d814b0cca013c03780d10b3e16841508245111a21d41c68c8d0446083c62d8a768067016403e806300de052c2b48561031a0ac4068831f0b5208341c6838b006a16ec0fc8211047601ec04b8033147628fc18a829f044a1e8a019c04f0422052c2b48561031a0ac4068831f006605dc04540978b42290453a829f022d022e027829f012d01ee037818d140e283c0a9831902f100d602c814b0ad215840c682b101a201f418f820d071a018c03785a101161c240ce8099006a064403d8199035e04cc5018096826728f44fa8d21015e046468d40978b42029c18c8c4d012e21d42f0820f0d4627ec2f78132835f158402c818d0b5616a42b381770782310c09e844714ce33520ccca41062e225a03dc18d140e283c0538d0a806b0c8c0c6808b0ad2158415b806300de052c068819d041a0e341c7838b02a601ec5208a3d14760a9425d8d210c321a0c2f285bd012e027466580af006901ee0ce818d011600cc0bb8199014e0c6404b8c4d0bba088c3578c5b1946181c0b581c4806706bc10980330632276c626403393c2295c53a8229006601ea0e2c1a1022a27dc11289fa8333022c53189fd14ae33fc0e08c670265054e0c68a07141e28240538319189a088c1128c5b1419018e037814b01a2063402a89c1137e26cc0c28247009e0c8c65789b702a60c6462d822300c631320bcc5bb00a61b4450a84f90bcd054e037818d00aa26fc65789b3136e013c18c8153136202bc08a8191139a0f3c04b85dd0bc21abc35186070bde069c07d80fd053612dc106415380aa26f44df85a902ee26bc11e82270f9104ce057811501f501f602c814b00aa01f414481fb1382061403e85bb00aa271c4de81330a1e274201ac035002d04ce03785bb09f220040a9407d80b2061402c818d0116052c068807d0cca) (ReplayFast.packedGroup 6 0x24a40e2814b040e12524f6c3fb08ea108a447c927057a0b1c44749e786ae140a4e4c4b1139126364c6819105c3065c1704945928a1fca4efc2bd0f6126362fc89de8e67238c4d3898d058630b439949e5857a23424f1c2bd11b1278616486fe93b311fc4ec49518b36265a47bc59b11ed22ae1f080750751087e1ee89508427129c455821f0a52084a4efc49b072d26864d085210fd525a64ef89a28bbb16142ee47e987ba1a823e8c7d112d2148c3f449df8a421fb23e8c51f0a421f4224dc529093527762bc88de93b7076460049d981c210aa49fc45708d624fa35ac5a10d69275e179874493ab038424447c785de0bcc3e34927924e248a410c79705e220824e8c21b05c5237646e88268df30b1c15e82c90df11ad613d86b48bd715bc2f549cf86f20dcc1b38bd68c8b11f432249cd857a22b24e5c1d909dd2726292860c938f11ac41449c58b0615b23fbc2c30fed270e22684248e7f149439f45818b4209ec2c0856c8393072410d49c18a4e126a4dfc3f5130526f6063829091f3209c16586f691ef0fdc345465b91ee196c1d347ad857a1eb23d5c2bd0f550c2e18581f311f126ee15e87b2937316642b8899b0fe6267c4ad83f70a3a117c2fb47a5857a1e924dbc0cb0ded26d639f8398936710d459c42af84f6071418585810d760aba4d8c2c70ed11296235882a8767067c32f4213894a057c108856b184a084c27983b3031205fa4d7c1fd09391a2e2b8868a8bbb071418585dc91f723ec14845dd8d7617724d6c57b052126ae15e88c08a9714b42a549a9837a138a455c4a71155262615e88de93030af43d34945858e1f2249ac51d0a361e4a496c075075524a613d830b042523e62c285dc911701d411d82fb0755154e2a9884b11f2245a2a9c88b0aa5249e15c88d68ec30af43b0491d8c42105a482c58309f9240e19a839491f30ae445f48e785721da2461c58d101315dc2bc88c68cef1bdc161880685cf19dc40482e7103119de17782e911cd17ee33b85fa91170b1c15e888a903b0b24163870e8cf70b1c4904615925e0b1439a4553903a0b043fe455191f2208224dc4b30c1911162c18444892b18542a88553093619ec24a46158d66185433888c2920315842d748ff858e244247ec5050b1923ee2ae841291f30b043ff48f78cd20a3420948f5819e033437148f388ae11ac49a48f1804a0a0c3b8c4070ad912763b8849c8bd30ba42f441c9839213ca477c58d0aee215a476c56f0ae2212a329c04f0ca518562cc8614863f117c230895284d309a418f48eb96fe0c545c0486f816e03ca411c45f08c2113c4a046eb9046200c160886e8dd31bd437582c10dd10b66174859d05b123a62bc8806902316742cc881091bb0b0440348cf88be118441b48cb8b3221b225ec7f9058220da0d1c0a103450f9605283e4813b027425e46cb814a1b2a360c2470d8119ce0288672911b029c63442d5849a0b523bbc3d90eed1dbe058876e87030dac1c045e78a3e179a2fcc4a3111900862cf85a102d200841cd818f0065087e1cb839500460cdc2fc821e9187156c24a48ab82be08442b582e2912306ec357488d82be21d22eec27b055d096612c8001001e173a0e1c11b0385017662f805c893f177424f4885808e03ca3dcc2f505ee1e7233fc7b90cfe2efa43ec4a908491dde1b287a28ee31dc4585449d8ee22c6424e8b1a8ee31ddc3b8487b838209440f74877894221d61fe821090d71c1c37b82bd0e69200609680a100b51f86022807e8f8b0fdc208465f8cbe135a3e0c4dd0b5d1ee60b9816d16991ede21a80fc8f6b0ebc603861f06911e8e3d1837106ee2fa23d1cbd706fa2f6a15bc587056d1dbe018817101a50e061b1876e8347046c0d1805a85cb0b941c0477786d20d941b58bf482ef092c654406380c605da3b9cb1107462b623b8c77106f60df45f5477197ca0dfc5f4476f86ba2c0a172c2e50d59070e12881c28edb1db45dd817116a91db60b9816d16911c2e3858ae1159e05bc56f470b8e162b4c0b88af48e1705cc0b68ad08bbb005400285dc8e131494276470186ca0d8c58e46f38afe164236ac3f508211b4e08e8adc8da304b4095812116cd04060f78c6502011a16253815f02f918be31784368c8f129c2d7462f8c5e1a120ebc1c10c8e19341278c570512075c0f582bd0a111b2e2e6864b06ca0d34003805c8d8f091425d449f893e07a2331c4a7030514c6194835b06990f961f285310cc51b1619883928d830c54130430984aa0c2235fc0b302011af602786668d77073410d467b85be19ea35bc523074d1ad61fd86b18b0e15b2357c4ad09c91a8617b86a08d5316b4351c17f02fa0104041462389de13b402586228d43148c03a850d846a0b741d644978a1a125a34fc045010d164e23f85928d3b06f4190469987be14fa34bc69716860e7c59f469787420e8c5d6450f87c2143a269c65f09a51a561358693837a0c92341c4a908e618421c6c23d071a05d2249c38b092519be1c7866e8bbf09ac18f4499879a177a169c2d309311a063418681170205c45a946838d062ee2348c1fd06491a3e201820a8b8b1714209468d82e605b45a545f78bee1ae2345c62108211a0e5b88173168d1a060b6816f165919fe0b88b588cfb011404141d183a215b2155c0b3055503be1ca839b094a03ba339c251194119b66038211083a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad64b185230fc91a2600f85928ce3078427a45fb92ce0cec4a74593858e2462178c7c7104a0bc43ce446788ce03a22c0c46108ca11a438a44c78a4217aa233c46308ce2532252c8d708be229a23fc2bd08c2056a0e2c1c512290e661cc883710ca117c42543998732233c25243999062119442341c588d6242a0adc8b908ca2282074c72f0e32117c39040e7886e1ba2039c0e7104623cc03940e782b603a4073415b92e625ec22d893681d3114c232893c81cf2534228898680e725d422a8938803f03a4073839906820d1c00f83fb0afe025c0ad401f81ce0d0c2d084b1073217bc1f585fb068e0d0403984c710ce21c435b86f508fe07145f98419083e2e8c0ad801f0b0204446298bb288ff12c4070847f084a158c2c9439981d2039c1cc85fb89620ff40af82af041511d623586ec873301cc0738343139221cc1a0839908ea30b435a447590e60fac26388670d6e17ec37c86f509a21a2435388ef0ce2141423a46f587c20f8c41445fb8bf611ac22a88548bf720dc22bc4571059087610e84b70bf51bbe3c982f1103519ee3ca82f1103d17e62cd859910b50afe37a8805057e2092269c5790bd50c2e21189d50851039e18580e6843f14d427e40e781ce03a613a80e9052d039e2fc84d3096227b4039886701ce07160e286ed08b220b20e2c46d08aa1bba073c21f0bf201cc25889ed0b4217bc24d88670d6e134c0e283eb0cf610a4073887110da11d41f18bdf06ee019c58b46f9908221744348835071627d210fc073096217e44f685a10bde126c43386b7038a0fac438821f17ee0f8c23a46b790be12dc42b421f907e216c428821f096e2fda23ac829105a11d441745f980e612c42fc83fb185a10a407488730d6b1ad433b46b3904e0bc43cf45f98d660384258867b0bf11ace25884290cf713c40f089da8ce321a428288328cbf20c428288628bf3122421145dd831a050224ac523107d1176237845708d61c4a0adc281004a056c4e8428385061174238893c85071c5422d872485030a041418024886f10dc18886f905720b1438244378df210dc44a447587c211d2248c59b0b32265223ac38b0cf510de15d870c80e701cc185c5f905c3057c17042af86860a361988394840f0af44f041c5898e12c44f683470682131c1fd84b1182a11d421280d9004a025e2d0820680e701cc04b819f06861c220cfc19f0a3614743eb419f8fda148c4b6409792d2147428c87f080e70c2c2b984b100e6067c19c8343012e265c3f189611336252c24a859905e60f744c2850d08aa01c432f819b02ae05fa04bc573012e071414682f30fe61f3424a84550fb90a362cd8343067212c42d0823505ba0a342f782af096e0fe422a8c05126507164d28955092a11544c54097868615cc04b82f30fda1fcc3eb87cd071612541ee8490812f166c1a183390962168411a823b05ba0d4c04b81c5051a17bc157c7c9068612544ae428d92e21fcc4ad838b07ba1ada0e2c4370519025e1a184b10b4226944b685ef092a087c04b419f80e612c42d0849b038a25844cd89ed0bde26144cc83e109a61cb422c89970b3215cc3f182f30cbe067c49082af05762342269c4b113b107162b984b1038a1134211842b07f6038426985dd05e61f7422c86e68bbb113421183fb07e61774393846d1285177625b8459180a1c72269c98b08b21cc20e2c4b11392071417987ed0fe61fc43eb89ed07c20e2c248c67b0fb907164e4859b0ae612c411d8353038a1c5c21b8675131e30b439a85dd0576239221bc59b0d6619c435c8491096212dc5fe83f9043a134c1c5814b033624a40be88b501c210dc38e47178b3615cc258828d0e2e19d44d3892f131e0f84616865f033e1cd238bc97113da2572146c59b0d6619c425884b717fa0874269838b0296066c489817d033e038438e41c5934a268c4b689ed07c2025e4c584b709a101ce4c68717038a0d0c38d89c907d601cc17987f10fc61f5c1f0838b17de107c1468b9a80e71c6c1a183390b3215cc0b5823505ae0b742e187330fc625844cc894b127e141432f83ad17fe0e0c03982c9012d1cce2b98599046a0b741a183390e66251c4d087c98716125c1d383dd12b11cce1a183390e661f24489895d0d6a0b0445a471b88ae11bc235871b185a250a3e4c5990ae608d416e838b074e0f7447f473387f220720e2c7170f92272424d81c505e61fc43f187d707c20e2c33d87dd185a0b24373467b896e17ec5fe41c5838a19ec2ee89e4838b1f242cc87d3128e26841c581c50ae608d416e8589050e12c439983e10cbe0ea40cd807103060384164886a9343257461682c90e39251e2cc85730d6619c425b821d07f230140a582bd125222d23e9c4b10fa610a41f983fb103a0b1c48d481d8ae612dc1638c0512251f26258844d08ae11bc211842b07f6038439342ef85de0bcc3e447d381c2207238bc99712a215cc3f682f304760d4c35c86a7093625b44e489a307c21c5c4aa84d10a0a12dc2c6898b0d6a27723e8c7d10a36147428c87d2927f0f841ee8946876711b41d9421f87c2087a38bc46f08d624fc616871692d7268428e85190fdd1fae3f5851b0a3a1f523f5c7eb0a4625aa4fac3dd17e127be2c28c4086170c2c33a899e86170b1c49282bd0616236224ac347068212c42d083fb08ea184406c857f004a081e140856c838b) (ReplayFast.packedGroup 6 0xcb61e6832d0699142e2518874892f147c24b435f86be2f8220bc0cf082d12762ce84c684e709cc61f44678b8a1632173c5290c1d0ac625386888557128c31a41ab809e320a0c0c29d10f5004e123866718fe1b02001c11b0d960d9460b825d0026000c2e7415d80d60aaa086c3e90729040e23e887c817b149405e81df09dd039e2c281f3021a0aca05ec0e7017a119c2d240bd81ce149405e80d5868613b205ec525017a13b2062c103018902f607383450a4a272c19f802501aa12cc0ae80e7068a14944e5833f004a035425980bd035605f205ec0e70a4a0cfc1738467017a1c840c082df061d0606259849c817b039c1a2852513960cfc01280c3017a0b9c23381810a16063c158450b89660c3c24ec0330b5d0606073833f07350576205815d0bc2189c0c043458a4a0d1433844678966149413585af0a9a13b41dc83af0f32008a173c9c101cf149407381dd09dd0b7e2c281f313cd0afe041818281cf149407384b1139617740e2871b004a036437785ae838b0d0427640e78a4a272c199870909de163c0f0862301ce1ca40e2830f006617920e2c1bb0be1039e1a4832f184e0ce400f8731061e0a1401989c5057e120c0e280e7003e0c3c17381ab0aa20b7a173c483038a007c0fe81f70a02151424e82e70a16119a228c98f12b611444bf45518d6a2f5418d8bc2886f223c2a842bf894e1aca073c2bf086e039a2eec525068e19c20bdc5dd02f51e660c4803289ef13dc2b645d5837617523b8c3f70829163e29284ef03e61ccc0f0858e8e7f064410547338b0a140a252c109028d056e0ad84a48e6309ac386472f872e00ca16cc20f05b11cae62e80d28e5316842f247278b3a166448347258b061dc2390c73f07351ac62cf827d0d611a260ae86888d63100c358471b8e7e0e52011c17f0306008c05b818f009200cc38cc33100491c4617582e90f3d008e011818f00af015c0194337866e0e4a0adc15b08d61c4238bc43505551c4e1ca820a8b27164c4df89788c8f167c32347119136228423088a68e1b0fb42a644679272254c498846712911be62c2827d0ad91176197827885071174141427f97da1c045fb427984ee09e4012427d84fa09fa37ac04519b5119e28d88f684ff09fc012427b84f61c44237893684f711a4230871481d3119c074827b12f51bbe01986ed8312063c0be44078b0e101c13f856c855b042c15640df81be0a622d2c6ef0dda1692377c70f125e0b2441346ed858e23e20e2c399038a0b1c15c84a5894a22fa0e2c1c5121e245c22f8922838b0714232846112190b7e16f89248d6b0c5418b8bc084b3014c12c42cb912e0b2c38346b382b2082a05dc0b9017615b216fc91b1222244c4908919096e0b7a344c40b042119ee232884c8cf31314087844a8cd7214c22d88348cb70f0c60944ff8b0613fa317c2bd113118562bc88e28bf706340be40e78b12039c16587f68bf3168400f85e5895a16ba2d2c61510e5080e101803d03fd164e1fb83f912e9152e16186ec8a27213c22d8830857f10dc15f450b9072126e15e88a8892b237415e82c7112d11fe439892f05722392209c587186d101620289c487e7249c43242e385761ca2170c59b0b32264a15bc38b074d08361ef83a6803f083400f427b88da24e213ac62f09a1055e0ef84f0803f007c0ab8275187d007e15b801f09360b844338845063e217c41c884d08be09ea170cc330b2216542bf848485bf0cec1ee845f18621f1215bc2870cea055c106c2e10419084e2cc89a4841b057c2538213041908ae2cc823683931494277419f8a4a13d20abc19f0936007c0ab822b0732072442f831f108a20e413dc3f7056e09ea0e4c19f039108ae18f8399107a20c43ff8865108e21643cb8861067615e41c588f70f8a208433582ff05ba0b7c35683a7075616341ec822b0cbe144c13585250a95067e0ab849b033d09ee19d83dd08220e9c16e866a833f007c0cf827b05c60bcc3f982f30f56118417985a507ee0fcc3e687ed06760f741c5865a87e70bcc4c042e385c61fac4cd897112b6117c19d88f685c70b8c15e83b38766148c28d87ae876722bc28e87a685c70af44688461057a23dc45a833b115109ee00f819f0d6a09ec17987ad0fcd09ee4cf86b708fe15cc11d82ff057a22b4450850b1191067e4d5897e82af007c0cf839909360724476827b05c6055c33d42e391da09ec1d9867905c6052c49486b2876723b413d86690f8a055c377833b107109ee18f85f904f6168411d82ff06260ecc18f83f705c623dc209814b0672031c61289d109e6006c2d682da876720ec417833b07e50c7e49a84950f310b8e2f28845056f0e2c43641c9803e21320cfc49b033e055c00f897f09221fac2b9827b0f8e08ec17f899f05c61aec15b89d10036008c1a481c90b5a266c1fb82db018e104c4dc831e85b7020c0c042b7892208ec18982ff04f6052c16d859312be247c4a483dd06760ecc614872b1306042c15b42e38fd615cc248823b062609ec171814b1336164e2f28971071626920cfc19f02af055c49442ef8036008c1a4419f84f6126c00f85a10d6e067c28b859305de0b1c492846107e6244419d891287e71a2c1f98656833f126c27683390d120bbc163819f0bf6248423088f68dd3155c34546b78b3225422fdc94f132217ec23288f68d6b1ad428d851d0f9d)) (q (ReplayFast.packedGroup 6 0x2ce41e9834f0c9a315c3258c17054207ac008853a81a72c9c59d8367165e0dcc2848b3106520624596818b030e2ce458f83d3054a034a1b3cb3b1886162c5938137163e0a8422685950a122cc41b38433114e25041e884128a13141c593432d86e6162c2844037806e19942c0413f848e0c5409f8acf0146048464b807d060d04fe09f8067003a16fc31d832c8b7f324c2df85d1885a0d5a2dfc6bf01fe2c8408e818516450cb6123832c8a6310cc09280fe8a0f0624596818704a2062c0c28b1f16722c84152865d065617cc62b81ec86571afc2df842d166e303c00e835682030624596400d809e0a94195800b001a04021a8c3f1166909361b5834f0ba61f0a036c06d049a32821a6c1af16650c9e28a865885130c6c0d340ab824a0a24055808d012a03fc60b85cd05fa2b3c1938b3506c20d42144c2890c9502ae09280ab159e028c17e85c70fbe03fa055c1250a0e0f1c1b080ab069a003c3294507824a2cd419383d301fe2ce42f9819700fa2cb4196c315060d0c9e2268531165e00fc59d8367065a0d3459983270f690a2660b80fe83af00440f740378652176c1e38037069a061c58f818b136500de01b864f0ba2193414485db0cda2b3c0eb8b2b0a7a141a336c0a500bd075e3328b37033a2cbc19485db078e07f4592803703ae07ec59346658cca176c1e383510866199e0c38b1e8ccb192c60b818b0312061c59c8b2d030a2c7c32e829f0a7518260c58b388bb70d941b08359159e160659b819d165d09ee111821b165103a6074827b0b0211c4235871e8bab14ac3914447821e161c22345bb8cca2e3a2dac5b517360e8c59a45b5874a0e7c59945a7823603fa2a3c04901e5137e26f83ec8a5723d44db875889eb0d941ac8b0689b70dbc5f244c3962e0dac5f344bf87f62712257c33911ed12361f084d6815b19fc056441980ea0eb2207c36b0f450f965a88171176d0f560b88b4e80e31db403843d18aca140a1dcc52909dd0e2629484ec870f0a842d84369899a069a19bc1c103d50c8e0dd84e281030ee4040430d887606ba146c19103cd08260208086835307740d2c52b09dd068e2578343084500e601c808282a7015c1988032829f012421141338a5213d2094c29d0229049e0b9816d1689045e14e8894822b09440f640f784460b4410c40d384a212fa057c571046d01c60388b30806300c459340ad966e2de40b78b8680e32e0c0b78b7280632dbc0b78b7c802f16d400b841f006201c404dc11d025a04c45794071802e16d4038809b015a12a420f85af0332054c1b38116815b066c2548017083e13a42d483228137066c2548017083e138c2628a6680e300c40cd8017083e16d40a383e5033612a400b841f09c601c436d819102fd01de05d80ec8063066c00b84a9083e13a401884a9083e0c8c27440318b3e301c0c98032802f005c094809b0b6a0f9403885d5002e00c420784c9062202bc03b819b095206a4305860907aa312c069876f00f202b41ce80f70832045427281270326176c1f741278266066c5778127051a079a093c30d02d104560ca819115dd03de25484e30d120654577407789920c4404d801700620f9409385470351005e1f28017005204b42dd4069974a0d945cc4017895216d40cd801709ca065456e84a90b6a0f940cd85a7002e01c42ea806900ee0d0c36e407795ce13941ce83a109862b92034c0f70229005e2da83e500e217540cd85a7002e01a409686da80d3066c03484db032a2ba456e811f0db501a634184a909c62bac23d841914ce1de4571843515ba063456f88770cda1b443bd4017833616d42d380710baa1a0c1f284c9002e052c0c6868909b601a43608add15d610d433886de80d306345338ae316d200a40d140178d06299c0cd809b0b6a169c03885d507ca01a418884c90cce069430586090c0e31dc625836915c600a403c8077002e21dc5cb8c070d6a2e4200bc223073a013425484db032a109430f8b9516d20cdc097814f01662e4437082d107120e1c00b83d1037e082410c8b8886d30c4404d83e5099216d4341819b0b4e199c0d2860918ee1b4c37780b302a2123460386cb09b60da4574836715d90da61b4836b174d1bbe56e836b16d91b4e1f285b50d06066c2d3866700e217540ca8877180e1e0c365c6cb06d62bac368c48f15c91b2e5d4848f173d1b06188809b034a182c65d802910011ad6247812d0dc1199e53380710baa066c56f8b7306d22de426d8b7b0cce064c19046678cce2d9421a86de8d670ebc146468989521a221f2c4a9033605ac1f285b502de04cc191c32306491a260c884e28a8f32f402d4133804204ca191c5af076e151c1f7430d87de0c342a383228b4f11f40a443e5833612a4274841f09ca169c2da83e48ce304b408a818d15bd0f960b9816f032213245b98b7715be0d941e3802907ca0e741d08b750987130c362466796ca046c56f411583361b4436940af815e04540b980310e56069a2d8c5b101f516d6254819b188611f427483430b69178e12182608b6b17c41f741118b6a04420ebc1d7069d00562f1834f001e005425d463584160a3427843cb87ae0f2c26845c58a4a1712313c62711120b1c3fd462785820af440d46238c1e09f4209460f86aa140a2eec56b0aca111a2e7c56505290b96172858c8b8b09ac2a4455180961c621e6c3d30a61) (q (ReplayFast.packedGroup 6 0x2cea008c005159e003c593801107e2132400a802d005e04a4596402f8226132401b8b23014e003c5938193031e2c7c32e831b070d00b608980371646029c30b82530511005600883ef000a2b3c621803d0265004629b800f000a2b3c008825703fd004601b8b23014e003c5938245007a044c18d82610c5218ac6498cc104a6069c0088b3909962cdc09c8b1f0542075c07d4011832e014c59640059676003c593800501422c8c0c38189163e2cb41528089025e17cc62b8114800b00440078b27000a2cc41b5801504a22cb4009823318be1f0a002c0890009004e0c481931646046c58f4005805a2ccc037800f164e00444e98013166e00bc65c82fd00b62cbc5928027000a299c1978583087215b425d86c70502092c5958231165100be037800f164e171c65d87df0ce62cb40c9818f163e16cc5904013801e2c9c0098b3906fe1f0c2e38cbb0fbe19cc5968193031e2c7c218865d01f900b619a800f164e004c4e981af183600b4597802f06ee017c2e389f102ee2ca461080ef080605940e88220805b0ebc4814011811e004c59c83d3079e2cc4599833500220ddc59783af07da04341f74011811e004c59c83d3166200442e383cf16660cd43e1805f0116009c0178b2f035e0ebc11f83ec8027003c5938195032e062c58f8013165900464f880350fbe02540078b2702ee07a40f68b29037e00440168b1f054a2cb40c4819716462ce412e83cf085a0d32016c18d032a2c8459c83cf16660cd4110839b05a20552009c1c31645003e0078013164600dc0c3807d159d004e0098acf03f2003c0898c43165e02ac5924013825a003e0f787df001e2cac0fd8b3b159e004c091804d005a2cb459c85cd1976094c0308b2301420c5c0d381a1026e132458f8b35031a2c8403583f10a8a2cf404683d7194101860c3819d025d003e00780a70146013e5918037159d004e0f787df032608cc09f400f801e0c6c18a81011645003e0f787df001e18a43158cbb04a600b4567803703f22c8c59281a70026013c5984013899200dc591825704662cb418e80531672133400982a71669014e0ca8191163e19742e5401380a600dc59183d30996004c59b86c300da04e458f404f89922cec0f783c109f205d459e804f163e065459c83d7049214ca007c00f166213e459d80611679003e0498acf005a32ec02681ef0fbe08cc59682471676048c59c83d31942003c126409383de1f7c01b81f916462cec5928061167a086459481cd09f22cc41198b2d0126088c10d42338326063c0cb8b1f0cba1edc59c41ef8b8e181c312802d159e00dc0fd8b2316560c6c05381a7099207ba10cc243044a22320f7cb3b03f62cac01b8b230636029c0f8817504c6178c13d41758a6e14f41a84131865a2cba030c24902e900b659d8131165607dc592802d10020184591836b030e04fe5988b1f09f2013c59e41318146175c3e18b2f06fe0dac59b8b3109f2299c59e8441009e2c7a097c187030a2c7c1198b20824706540cb818b163e068459140b3830e04c4591408b966e048c0978187164502260968b23030e01f60908b1e809f013c0c4818f032e2c8c5908b39027e01ac08d81ef159d013e5968255009e00dc0fd8b2316762cac18c8539014e0a7c13083070c49013e5968acf009e01ac000800b01122c840c28b230236016c2e387df0b95013e5678121159e2cb412a8259164606140c58b2116720f5c027802d164a07dc05980a31655013e0c58b3907ae061432e8b2104aa013c63a80a3014a2cac59a8b3b053e172c2f98c1700fa173416a830900c22ca4168837f039a086459b8267011509660d08b3a827f063c0cb8b21167201ac09f81ef87ae07ec59d8b2b049214e4053831b0d7a31fc130413f832e2ce41eb818f164201ac56780a1011a1c5c09f8b3083432cb414f81ef167a2b3c05081a1164a00b4288805b1642171c0c887df1672169c21a84f9166106860f78b3d159e028459684f916620dac0d087c31672171c0c887df056a2c820f7cacf011a2cb414f8b2d0142325c03e8c88834302841b5843507a6096412381f7165505d629c8260816702cc035829f03550236567808d04aa09245968b2b0312064c0c7819716462c7c32e8b39023607dc592802d00b6171c3ef825d0f6e10b45988a6709e104fe035815d0caa10b40178a67165d04de052812d06d10306154856d0a2a0304600840c81ff07040f5813f0c2d01b609b8b3500a600dc591811d078e02a40f78b27053e0c5c09f80ff0be6324c03e825f0c1601b416681a1051605d4035855f048e0ca20bac1750c0632cc2f48302827f00dc591811d182e03fe07f80fb086a04fc32e41ef853e070412881ef0c2e330460b8ca1001603ea09fc191167104de0558b2f03a613bc29283b707dd02ae19c81d309e100de59d80d3027e2cc40fc8b25006e2cd40558137166e138409983ec833b0a7c58f413781562cbc09f8b3103122cb4333829f065502ae06981fb165607e4592813f16620624596819d18862cdc09b8b1f053e10cc055432b886614c42fa864f079a1822194c1fb165504fe0c38609027e2c7a183c639060d04fe19485f304be034c0c48b2d167607ec595829f062a04fc59b8125059d0ca60c48b2d030a2c8432e829f0655034e59380d30a0e2cc2069c667164e2cec0698b37033a2cbc1ae83290316) (ReplayFast.packedGroup 6 0x6062aa855908cd05de0f181a482eb128c30e41718ebe0af43a7416f8e860bd43cd40f981f22c641af8be881f31ddc07c8b0e80fb063403e40d58a520352080c2f5020105b6258842a82d3147c34c40978b42025c47840ef8176106c077416582ca05c40b78b8482cb00040b68b56807f0af4452400983f213c462181fb007e07e4197816509f613e41ab83fb08ee05a406b8009039e0092004c00902a505a60b286110b5a13ba0b2c3b9069105761ae84da82a32f8c5f5835917e9040620b80cf020104de09b868081830aa4085815101810556600842882a3167c2b6813f88161024012406d8d2e01b45a083a5175d04f62ce8908826f0c5c17c831507ca23aa099c4ab07d204c61df87e1077902060ee8267033e18b40408240825f131422341298a3221b2091c52b0baa1e04064884c823f1fd43ad80cf10f104764d887488237309c2a340f587f603d208ac8e70ead02be05786870ae20cec1ee845f00f6135c0b9850c82230fa42a6410d8af222d2080c66f052103fe3ff846b0ff103f615e886c80f301e410540c3818605a207dc50505c9038e06b80e3004903e61b184f4809b160c02640f78b06183a051c0a3093103c62c3867881df011c61a40518a3e0142069c5710bed02ce0cb85fe805b15c401640a9895a0c8a053c1b90d5d029617b85210d7102862c78708813f162405e409583b213c2049c1b50be10246375809111260b1c470409185720af4495408f892a11fa046c5830891022e024841f184e03c2044c47b0b2901f601c814080f715c448e4079851a05a2037cb0307422c02036c697175501ae146868e80c316b4135854c80bf09e402b856c80bb10dc1f9405b921e229c15c883680b311842f54053827a00ea028c3e10a7d013e2ab85550bed01361aa84fc806f00dc42f857911a207cc2bb89850aea183c026827d03c2080401f84f0809b15dc4c2857911a2104c164872c806f15e413988d0806b0cc41cd402f895213a2016c0cb0bed002e0058b5f16b608945ae4027804e2dac0958af0804f04640908ae6803b15cc16c401b88ee184200ac2f70a46222a009c1d313790046258830a801f0bac407400d8bf60502003c3c9013e0e8424781510c0217f402c85d90722001c03c400b80162f4c1148bd0801708b41138bce800b15141364003838e0c9a000c00f164e001459a801b0002004456780371646003459c8195032e064458f8b2d1642197412882a500d6000c0d583db0015000e0068b39032a2c7c0088acf006e2c8c0018b310226047c0338b37003a165a006c011159e00040028b35001a044c033803f165e0dbc59d400d800a2cd40088acf006e2c8c26683c90036003c5938051001a2c7c0c9818d165a2c84128806b0abe094c18b81a6801b001459a83c90026063c0068b2c8027003c5938011159e004c1228b2b03fa2c940e08b21054216cc2f98c5703d5004e590806b0cba001459a83c90036003c59382a1035500460008005166a0df459d4001800a2cd400083c516660f2459c8003166200441868b368023003c5938005166a00041e48b39032e2cb40ca8b1f054a062c59181910cba006c267811f00170c5c2d84001800a2cd400d802716460004567800b165a064c58f811d032e2ce4266818f0cba2c840078b27054216cc2d885f30636315c00a8b2a8017001459a801b00022b3c00580271646000c598800f164e0144128855f04a6003458f81951672133418b81a70226004c220801106ad004e0598b36801b003c5938005166a006c00582510761002e0028b350036000c598800f164e01bc035809116662c8419a818d031e2c7c59685d1001900060138b23000a2cd400d800f164e004c035800100162c840c6818f163e2cb408d805d0b91004e0028b350036003c593830504a22cb40c9818f00262c7c59087c30b8e1f7c2d94027800a2cd400d800f164e034c0c38189159e2c7c31b8b2c80370294054804e8007003c5938003163e064c5968251000a2cd40c38b230152006c5678365078e127a00dc00f164e01440028b3500062c7c0c38b2301520f1c0c68b2100d6064c59682511942330464c801b0272009c033829b007e0444597842d06b216e200dc005166a000c58f81871646065459c84cd166e139c00d8361085e1c54084893c80372cdc00180b3163d000e0028b35078e003c593805100362c8c0548003086a2ce40cb8191165a2c8432e8251054a01ac65081ab1982044c08d8acf004f003c593803d10f62c92001c005166a006c59180a9078e009c596818f1642000c08e815c8007003c59382451656001459a801b16460f1c0548003159e003c59381fd164a0a8407f4027800a2cd400d8b23078e02a40078b2704a2003200dc005166a0f1c0078b2701a606140c58189159e2c8459c8b2d014a10d407c401583fa0cdc5924011803a019a002c01500222cac0028acf001e2c9c0fe8b25030207045968193163e0a840f54015800a2b3c01b8b23001e2c9c30b8c1713e6005458f811d0b660a84590818f165a0944644401583262cb400d8015166d006e0078b2703262cb4128818d164200145678011165607f459281c10c2e27cc309824f006e2c8c09c8067053a0c5c03d801b004e0c0459480f703a9005630b825b0c362cec0028acf006e2c8c0078b27002a310c089829d062e0b3a00ac2a30262)))) (q (q (ReplayFast.packedGroup 6 0x1ce18780a080d71c241a38525038a07242c183fb0d0603bc04b830f02a5015e04980478b16007438483470a4a07140e48101016601cc00e80470a4a07143848347050207244e580eb01c630040b080c4808f07240ef87270166162405e87090672007406a80030ade011c15e805d0582189c3c787e90e99011e0598589017a007402b80030166007406a8709061e14940e280470d8a00cc0e483570bde10741f689af0c59011e38482af008d015e001830f0e12035434f81c90a4a07142c4858307f611dc157805700d612fc07781cb050a02fc2ee80c3031602b407e410183b609e406d82968167007406a80918a4a1cc2035c3fb094601aa023c3fd09461cfc0f3401d835200740238090803b00740808003016504060238091003a011c2828003117a0af4424401d808e0074048c1df00b713c414a82990b9e012422e821e803b007402d801d008e000c2c48505012102be2cc80ae803b162c001801d028a007402380030a0a04fa00ec01d1072000c24d408d88f202a200ec0470a0a0414001808d0202058c43882c9057a236c3d88703036e147447b88cd094e01ec063868502fa22040a5801c8203011c282810503a6000c0b1887102020af42ae88db0f621d9c28e80d282c70ce419d8389021f22c415e8840811b000c087808d028b06fc1798838823b06d439e82f30e9d0236087883909e20ce4277851711ee011c294810f011a0674001807b057a069c063889f036e19f4331408d86720674001856f11ee1ae434581bf02e219a41fa8417105a20bc414808d106a00541f083850b82197a087c4f109de14a428b804700061414082811d021e04fe43882f313bd043e00184ef0a5213c419c88710a2e23dc15e810f119904762828339023a047e0b7814505ee1d5208ec505000615bc47b868b0aba0fd408e810110821d5442980af027e218a080c2bd02021d9a08ec505023a15bc47b868b023e0fd4429813f8f3621043aa885d0342005208fc28f00f50476282856f00f60a3c3cd88410eaa1fa432f41118ab21042023c1c903be011c001849481fb04743ae40618a9207dc03040478392000c023802101fa077c05940fd8e121494135862d01fa073c30640fd8b16011c0e481df0e12171429681d30672162405e8003038e01e615e883880c3299c280404780421c2429280610e12000c0e480fd04d618b435981df0b1202f408881c90a4a272c384804b0b1202f409f8047184e01e40b1411182220af44264111916e21e43fe87a90ec622ec0a6851d003903f601087090a4a018423281c903a61c2419c8589017a1494001872703be1714135852d0c5a1acc08f8111184e0ccc03c81c7035a066407e41ad857a0c7a03cc4a100f1047e384826b0c5a1acc2e2852d0392077c393846503a60ce42c480bd000615bc08f81cd02c709ac0e487090096149438680478a4a272c0b18046823f047c0d64163827e058c2f040618c1a01840e7c3b509be17c20e6c0fd0332147415e879e833315bc0e68199039e0bb41748736839f0af447b8794839b07340e782bd0f19073e17b82f30e95073615e88f71019071e39381ad0ade047a0d6c87f10da06b43b2411f838e147408f41c7838e1e8208fc11f0332071e3c58739035b09c4080419985d6083c345855b05a5047e3fa87a1023e0bcc03d405b8006162402d41598b3a16643dd414f8a060cbc4f34145850e0bcc0b74133880203aa097c265195504162cc89a282072104436838b10b903c617982e902de007c3de4003800603a2075c1e103b20092074c53513dd0306600804c810306f4319404d81c6040a001c003009a14940e280808143015c31e408181020b7a046c79110521a843a7408187f611cc097404d8b1202f429280810006162405e804c80e716242d2406586d60d8c573406384d6297c2ef404d8b0a1c240f980a1067e279c0e4852500c6153402187090096013435883c30265018e29283e9066601341aa80f0809b149438485b709dd011e012833f0e1100862f6818904d1000e2c480bd0a4a161438481c90096000c023802109120a0c02681c513ce07d40fc819901d5013602380a08043012c2c2804d038a279c13e81f501d6009460080e300420412026c04b0b0a0bbc1a4848300e60cbc28181f9033212e40608144808f0234001c5890e12072402585250006011c02681c507f61ac41c986f90e1a019c0f9806280071c240e4804b06860cfc13e8047091603a40328002811b1c2419f82de809b0d24199848b01ee02340264065807a0662001c5850cae101c00180650565034e17a80cf01a5043e0d684a702b21a8a017c47d037a00ba05bc3fd094601e405b820a808b01140c140eb98021be206dc0eb01b5023627c810f0119042e0a7842480cb110c399404783e616140858623055a01941008189008e050206dc0db0049070e1f086a08223149c08840f588e603d20d0c3850b8102ce0d0889a815302cc05441bf8f4a1e420d7c3ef09c9016e0d7805a80df01b4090806f0ee60e7c1d28ad682db10a40df816c838312dc26a41bf87f612220d7c1af110e0af440c41b585ea0bdc3c841af858e12f20d5c19d0bd5069e0d382c9057a1bea0d3c54b0ff100b6234802c834b15e402c41a1857a20aa0cec59912a90646043869f008210a20c2c33d187505a647e85050cc205a2037c06f15a9) (q (ReplayFast.packedGroup 6 0x1ffc3fe88e900b1002e002802300b6000c2c482c3057a002c05e809d003e0af41618579009a05ac2b7858d0d4a003c00f8811063e030c11b400b80b6008c002801f057a0c7c1618579009a05ac00185890392002c1cc800f90220c7c18885eb0b1a003c01486a50d561ab41f385c306a6179c3648050813f03fc44e82c9185a081c23586fa813b069c61684750de1008e002804d004616a40be403f867213c2016c09f000900a63c982eb1015002e05f800a804706ec2f284f30cfa008a007c00f0f2d007617a82f30e7100160d481c90009002e436884910c6200c2cc81a4800b002c002801d093611944d5401d8016001402d80178cf620e2005c7d1000a016c001800b002e047c00e87d1007e00a415e88db117a23540578766803b21b442487551082218c0578834802f005c04e801d0bd60af42ab88c101a61daa00ac0cf027d002e3e8805b0006002c3e8800500b6000c00b8015013a007401685eb01fa202200ec2bd0039027646588e90bd5005e00b803785ea0bcc3a3401791d216340528758802b1adc00280030bd615e401b84f1095e2302002c1c9000a027400a80b700b60af400b40b791aa11ac452401790c611ac41a401580b60274002844d024e02dc087811f0fa20054170856f046a0af416e88db0ece1ec445288cd002e01d41c5836d07510056170856f0cd61d543cd8103002a03d204ec0050fa2049c02d80f101f6016c002844d024e1f44078809d0176167c25183fd0c3e0aac085834101c20a0408282bd138a2272082c9c5034d03c6226810d016e041442282bd116902de25483fd0c3e0aac08582af01e202dc0b3864501d9043608e864508e2043417a82f30dad043637282f70db1041635b810d057a22a422d83df0ade0af411a82dd118e1dac08287b2821b1adc2b7823505ba20e422d83df10ae1e7c3ac810581ea0ce420c40fb81f62734235862e81f7271c41e409d823a11ac04e874105e61d4a04ec2f7013902ee02d80bb0b32016c2b7823505ba03ec1c584f10672125c10683ab0f9601d43be40fb81f60af4464846b113d03ee42c846b105d02ee43682bd11a611ac45140058fa2016c00180050017047c08286150bd5001600587d100b6000c00280bb021a163205dc1bf0d4a1f440da80ba800b016c001856f000a163427885550af206b419c876b03861eca002c56f0d4a03ec0ac8005046d05663a382f30eb103ee35280fb014b1a9c2b780a481f715bc11b80db803a0af4465409d85ea1e5a005c00300b6002c30a8105023e1f442f54029857a22c200bc92d08320e2c1ec88cd005e0b8a005c4a90fa2049c188805b000613bc27885a906721a7c1a380171186202435286ab0d4e0f9c16b85c3013a0ff431a8029001602ee2b782370b3225b2005c4f1068e0d0434f8339000606ac0b483df0a5a03ec2a1834b04ae14040f886bb004a002c0b381590bd5027646186ab0b860b5c35283e70d4e202418880db0053047401481b50efd00a62b7816907be0eb42a18383045e00a412480a50139005e34184730b0602ec5b180ed002e06f45e640db8d6e036a0dfc7610ea106d617b82f50f2506b64f18866814b168c05282f50f3d069e289846b08ad04460888236834311dc213419d917e231422788d6833306643ea851f0fdd0666291852112dd01a60348aec830306340ca850a82bb130c1be8701161905460a889cf03022f841b08bda82a305440ae8bdd06c62f620c0c36d06b62fa20b1cbf902c5013e0c0804e83131214379848a82fb32ac13285ff037612b42f2818f032e05fc35483bb09c902c61f188b0800f2bb458c8adb15ee1c2c58980b1000d05be5e58365178d05860b7816106fe0dcc1bc8b0282f71c94202802482e316d42dd8b8c82df05840b7837506da2c620b7cb0706f62f820b0c16102de0dbc1b88b1a82df2c541bb8bf482c7255c49883e1129905865f18bdd06fa2c120abc9dd0bd504960c98140805700ac014800081f32c540928af0808f011c07c415387ba25ba0a2c3df0676106209fc5990a32013a078c3fd01e20cc4105404f809e17aa093c05b0929005619c801482030ce41c4406b88c2135a028c3e10a3e0144246854307960924637404d892a013403540fd88f21704260840312061112078c3fd0e2503be0e982e6804716ac011404f8a9e013a071c523115503861ca80b680b7077c0e4805a80d701ac16540df81be250c229893a81bf116c2328976805b17ac2ab85790e0e2304016876a81b720242f5408383ba0994102400d801a12cc04140c3803e030a062c0e1096205f2061c0f1017f204c175879a816716742cc887e801b06dc0064083836e020c0bd406180c21cdc175874a81430284230846f0df902b60a480b5028d00c6018812707aa2ed2050c6ff08d222e204bc3f7092501f6388865080f301e417582e90f1501e63d082f30fe901ce33e818280d70b04161870e80c30bdc176878c803b166446f40058b321e1a001c01d00c2001403c8005000622a2026c1df01bd001600e8061000a1414001804d11c501860ab8619187e0d0413b80da80af12c407081b7030601f40be404d857a21c2002c1a90009011e207838115fe0dbc5844005803a07240238057184614940e28709068e000c0e4806b00c201cc14085a10952272c0758c01009a13dc0b0820303ca00140cb818909c9) (ReplayFast.packedGroup 6 0x16c00281e103ba07640938089003e010404d83eb0006046404383110032162401484830282001c190404190de01044e8400781d2041c21e8441026a011c0708065016e15440c7800700e214ba04dc12700b606c408c4089824e162405180890b5a026c04240a3824e016c2d58119013706f434e8197035d022602d85e5023213b408d8127037a0014192832103fa0492034c0370af20af44388089093a1e7a00bc05b01d211944d58016805b230445a88070f660bcc016402b805603a201ec03d001d0196034806501350256232809480730f8401c40a1814a007c0594029815a00a204dcb9315c60df45cc4099817601f204ac46b12f900be1f7802e809b1284260804c812306dc0624043808619d44cd404380b6217c02589e4801f003c02187348117210c3ab80750f390226306881681071464115401981060aec16186750031020e089800e80ff04a4438406f835225aa02ec3f900b901b602580a9024d019e2f5804b1011017622c8274809306c4252402785e6009a021c2bd01f9010605c8104807b1134089800f05860aec2ca80188077000c0ab40398a46106201ac51b056d00ce025805c806315cc1798521047500ae28f8144804714943028001009600c423c847d0046149427784ed0d2a049c24081dd0fd6016c178859309220ce4226802a806300cc01d84e3095a12a429284ef006202b40a4805b110900c629284ef03fa07740118039006a192402d81f9007602f4349803d0082050c0c6804b024e064c01881150ee900c602580310d0204dc08b404180b600d43248033007600f427184a9017a008c08d8708807b14940fe854d03f200d4011803b09ba04e43e0873b01ed00d601e8c43033d00ce01a80330b2a02f2019c0230a4a00d402d839700761c240cb8195006618f408d8143000100d626c80230a4a065c07b40238cea02f41f484ab0a4a010430285af1202159c2b481a901ea00d4011404187d21494302865b0086153201dc1b3000100ae345897e804f148c35c40238a4e04c200cc05b10e5003e007804b00022362007c05b0cea006404480010122008c00c80990112000402583eb01d211b4015800f004e00ec0208ba100fe01240968067162901060958c43162900ee0c680010916022c20e81a9068e19f416d818d0081009e0008027007603440b080470882122201dc03b17ba2d841d18bee807700042448441008e00ec0c681030083032c0c380dc804f240c0a8848b03020e5a007c0e900020fac0118099001e0344621803b00da240c0a8848909160fec0ba842900da16b44da400f80020fac0118099010605e401380c7001e022c04d807e801f03a400083eb004605840238489091610ec21f890300de082402080d9012a003a04cc04b0ff60b24459407f97922e840c3813b1762048407c402b87ba02c200cc0010216000404480990056008c074846d0096032c29480d509de0064064848b174e00f41f88ae906fa2e82015c52900460004025810b0042032c2e2826b068a153403f8067040613e406a8709003202840648189075e2e545748ba717162e7401580a28133012c04c84b30a5203fc33b88048133008c29484b301fe012c16488e48113008c025810f058a016c403402380961c1a000c11100461b8c08880010e3a021425585910ac20262000c1a902221b9c0008085823a044439a400180460e74042805b00ea022400c81230001047602d81198b12012c435811180b619d40888119057621ca08cc1110cea012c472411180b60b2402586768197032c15d82c300b61d5a065c04b0ed20b2402d87488193032c06487fc821f012c44b40fd80b61bda011c02301fa039a011c5ff037612b40978197031e22440bf80230dea0eec27640fd8b22165404480fc821b09ac316410b8b2216542bf80d50909041614988848207122c258816c81ff24042c840fd8afa160c243408f8096023a07dc04b00b6023a07bc72f0b5d03d627985a90ad903c6025855281c303c407040f3836e18c2078c0f106d60d8c57d40f1978a0df457c40af815e1e72059c0b30f721d5a02acc5900a903a602580e9093619d44ad40e980b620e2070c16f15f9028607080a1117e118c46b406d82e2046403640e780b61692070c0a10e09037e06f845080e31c2c06e836500e1016625a805881bb05945de81650d1a2dda069c19b0c7d030e2cd81c0818312a423e80c118020d0421140bf88fa018205dc01f006d012e05d804b01d102ee05d80e880971c240e4804b03e603dc13e80e701d502ee2c2870903e6053a05bc15d04fd018603082e70266068a059c7b913ad02be3ec80cf0e890296052879d05d62052052c2f305d21efa04fc3f501a502760b1899d02a6255a01bc0370eb20bdc3cf404f819e013a030c3ff0309016628f850e80a3063c0bf404d88f226a2016c465067600b2022c0dd008900b62b7802d0d4a16342aa86e8805b0854088402981e60522011c1bb095a1a8a002c1c901d20012007c17b004a15ac1aa844a801700dc03040058352001402d80030b12008c005800f017a027c00f807901660ecc026880705920c440b5856f046a08ec2e183530051003e011800b0b12056c2b78023000a007c02d800b00f202cc1d9802d04760d4c11a85c30006013400782c9062205ac014c8e3035a22d436786cd00a1003e03c80b30766))) (q (ReplayFast.packedGroup 6 0xd1c1a0814f0d3e0034034800303e208ec02782fb006a005400b401b8ae60072000c001012600bc00480bf0001006617b838c802f009404a80428013006c0158019001206a401f4009835201a40158029001215cc143802100e6014c00f8621002d00ae0348009007600ac01c803105fe010401480cf0c820122015c2230056007c016402b80320132014c0fb00ee00a414380190082013400f8069006500a6004803a803300242b9802105d2167401c823d071e08d416e8271050e06a4020805f0076008c14881d300560ee4027401780120a1c02a807b0c8200da004c1a9003203ec00b80010d2603cc053800d04ae00241ec8573007200842a080830d35006617980b0802f006400b8040803300e403e8048802f01242b980af050e01e40108019001e01ac11d835305fe03ec04e84d1096a00a4063804503c20764025805909da0ce43e286d500fe005c01680eb050a101202cc1b70b5a14a415f4045836e13bc27885ad0a520c940c18045047100e607d806300a100ce010802d003a037c04f4021801a14740108039035200ca01cc17700450086006851d00de0084011400784760d4c063803904760bec063801501120294214844d067201c428683a702e60e140308059000d00e61f0848d018600e203bc6430001010e1ca809a8073005404489c2803f00e4021801f011a0212021c01b000a0a1c0788039015602c41798573003e16b4021800d0b3214a4056823b00320c4c00784790372138c25a8097009d010e04380990116010a01cc03900c603ea01cc0510096006c143808f00d2006c2b9828700e6008c29086b90af601dc0028041008e0064137800f0522074c01c407780360014143805f80ee010201cc03105f60a1c039803b005213bc278844d0b5a14a419c8081009e00e4024401b80b60072002c0050166006c2d684ef000a02cc0d0834108ee03ac0838143016611dc1fd818b1811001610b8085015200141a080d701d6017c10b80e7042e017c072808e80bf085c00c800f08ee017c05a85dd016e04ec31840b780be085c00c800f08ee06c40a340b589de16a425f40b3842e021202fc0b300be0a541a180a9068e04240c380b5031a02dc076405f81660d0c0548347068215942b4818707f6064c0c6810900be02de0d486a2816702a410b8005010902a621085ad09d90196054806480af006402b800e816306a401140a181420872057c1a9003d02b628b80ab835217e203bc01d019e00ea02fc05f00ed02a63508052814b005404484248147012425b802c81431154074409d88be03a2021c2110085026e105804281331304021409582ce010a045c15f008502262518042810f100c021407f8b3e010a013c573004d01f61f180e8800715cc00189e880672514019403d84e209bc01e40038006022a037c00300dd01ee00180ae80f3000c0524073800602ca038c003013901b6001819880d7000c09e40698006084a033c00312d50196001896480c3000c3c2405580061f62029c0030fcd014600189a6809f000c4b8404d80062422024c003133d011e00188e48083000c4bf403f80061efa01ec003110500ee0018788806f000c3ed403380061e72006c00313490026001826b12fe003402d801d04ca008c179821312d60024014402380061fca004c00304d625fc006852d0012016c00e8573042609944b586b9000219a406f804d09fe010c0fb803f0ee10026001826b12fe016c00e85730a5a084c132896b01421ae42bd866913de0034014803d089a008c2788339082a0fd401684ff120a0024024402d8006263a011c00303a607dc14884ff00450036001805b003a099406380cf019a1e2439a81b7005a07840fe800c805b13bc27885ad0a5201ca014c5730d7219a42bd807b015623ea011c26f033900760018872802f0ac4021401587fa010a001c04b0005002e0ba8042800f079c021400588ee16f2001c05b0b1203a4002802300061134235809500c2001c0194003800a000c06a8127000f1494011873080070014001805b0b1202f4003886d00b6000c0028589017a2624003c0230352049c08683d9000e0af400e88c10f661dac28e804e800f049c43388e90b1a1ab41a98c2f09ad0016001805b01d2036c00280070016005400b8029006e01fc2f58579005900de15e802d0a32238a016c5eb0aae2304080868a8053036c093886d13ba00ec15e858d1176234c46d86ad07c614841a9806b01a61eba00bc0d50009005600280d5000a12ac09385290352002c02d8003000e036c00b8029005a00544dd879e802b006428e80150dee11e4033402d8bca17fc0dd864700a2065c0c780430dda139402980548053036c014401781b601b400b802990da277415e87af098e236a00bc01500d2201a00ac2bd0ed6238c00a88c0801700142268061002d001e00381a90131001e29484ab0352183403e4005824e016c2c4800503ba001c0058041003e00dc02d8589024e0014003804103ba0fac3e880db000603a40168028808300bc042400b800e00140ec81e100160304000400b80b6001c00180e907d6002c016c46b0359002e093800503ba002c39387d10053134c2f580670c2a046445a847707be2fd2005c01900f2002c15e80570ded001e00281dd0fa2000c02d80e901120254003872700fa17ac2bc802c800f0014093809b0d22) (q (ReplayFast.packedGroup 3 0x1ac025806300da0fac0388191000608f40278051071e007401e80110672002c00984f080230094010400d801200540028011068600240d48056800f06a4057806300b600240028073002e158c00f806d00360034034823b05f600b40248051009e008c01d80e300ea0e141c580890136001c0a58018804b008c01d807513d6070a010c06500c1006e02d801a803f035400440178b42002400b81e103b2007c0e28c01050215b200fc00901aa02bc00b81d903c2074c02d8073009616b42758069001200740278023008e0554013826f018e26b200bc00901aa018c033805b015e01cc00284ef09e216b41f580710672) (ReplayFast.packedGroup 2 0x33a80fb001200040048005005a001c00480050006028c025806300920144023807d014201740a5814d001e024401d4007800e0132001c0070096018c02d8009035201e4001801d007a0d0c004806700d615cc11e838f0016031c077829080070034003805b035201e400480150112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22026 : (runProg 6 (evenMask 217) (s22026,get4 s22026 0) p22026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h46 h63 h64 h79 h84 h94 h100 h114 h115 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u51 := (R u115 Z2613 115)
  have u116 := (R u115 (R u114 (R u84 Z2696 84) 114) 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u115 (R u114 Z2535 114) 115) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s22026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5323 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z6160,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,(R u121 Z2119 121),Z3449⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5428,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),Z6480,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2287,Z3754⟩,⟨⟨(R Z519 u15 15),(R Z5562 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1574 u15 15),Z6857,(R Z1574 u15 15),(R Z1574 u15 15)⟩,(R (R u115 (R Z2662 u113 113) 115) u116 116),(R Z4809 u117 117)⟩,⟨⟨(R Z703 u94 94),(R Z5792 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1839,Z7073,Z1839,Z1839⟩,(R u121 Z3048 121),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5345,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6232,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2180,Z3521⟩,⟨⟨(R u7 Z339 7),(R Z5447 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1349 28),Z6592,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2377 126),Z3833⟩,⟨⟨(R u28 Z554 28),(R (R Z5631 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6885,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u62 Z2787 62),Z4866⟩,⟨⟨(R Z779 u15 15),(R Z5869 u117 117),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1928,Z7163,Z1928,Z1928⟩,(R u126 (R u121 Z3157 121) 126),Z5208⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),Z6308,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2224,Z3613⟩,⟨⟨(R u65 Z428 65),(R (R Z5472 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1401 28),Z6672,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2428,Z3881⟩,⟨⟨(R Z593 u92 92),(R Z5678 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u114 Z1746 114),Z6911,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R Z2902 u64 64),Z4930⟩,⟨⟨(R u1 Z814 1),Z5996,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,Z7440,Z1975,Z1975⟩,Z3328,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5399 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1207 u20 20),Z6404,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2254,Z3689⟩,⟨⟨Z479,Z5506,Z479,Z479⟩,⟨(R Z1497 u94 94),Z6733,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2498,Z4743⟩,⟨⟨(R u79 Z637 79),(R (R Z5731 u63 63) u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1823,Z7027,Z1823,Z1823⟩,(R u121 Z2954 121),Z4955⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z6060,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z2044,(R Z7810 u116 116),Z2044,Z2044⟩,Z3385,Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5328 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1024,Z6180,Z1024,Z1024⟩,(R u121 Z2126 121),Z3470⟩,⟨⟨(R u7 Z302 7),Z5432,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z1290 28),Z6500,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R Z2293 u100 100),Z3760⟩,⟨⟨(R u79 Z526 79),(R (R Z5586 u63 63) u127 127),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1579 u15 15) u63 63),Z6864,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R (R (R Z2690 u20 20) u50 50) u51 51),(R Z4822 u117 117)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5801 u63 63) u127 127),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1876,Z7111,Z1876,Z1876⟩,Z3071,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5352 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z6248,Z1082,Z1082⟩,(R Z2187 u122 122),Z3547⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z6608,Z1381,Z1381⟩,(R u126 Z2386 126),Z3861⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),Z6889,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u114 Z2815 114) 126),Z4880⟩,⟨⟨Z784,Z5902,Z784,Z784⟩,⟨(R Z1948 u46 46),(R Z7170 u116 116),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z3197 126),Z5212⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5379,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z6332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2239,Z3645⟩,⟨⟨Z452,Z5481,Z452,Z452⟩,⟨(R u28 Z1410 28),Z6692,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2454,(R (R Z4309 u63 63) u127 127)⟩,⟨⟨(R Z598 u92 92),(R Z5685 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1760 u100 100),Z6925,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2926 u116 116) u128 128),Z4937⟩,⟨⟨(R u65 Z843 65),Z6012,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z7479,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5412 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1223,Z6424,Z1223,Z1223⟩,Z2258,Z3710⟩,⟨⟨Z485,Z5510,Z485,Z485⟩,⟨(R u62 Z1507 62),Z6744,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2506 u128 128),Z4784⟩,⟨⟨(R Z650 u69 69),(R Z5747 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1827,Z7046,Z1827,Z1827⟩,(R u121 Z2960 121),Z4964⟩,⟨⟨(R (R Z940 u20 20) u51 51),Z6081,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z2070,(R Z7825 u116 116),Z2070,Z2070⟩,Z3413,(R Z5307 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5336 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,Z6200,Z1038,Z1038⟩,(R Z2157 u46 46),Z3498⟩,⟨⟨(R u7 Z309 7),(R Z5439 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1313,Z6524,Z1313,Z1313⟩,Z2313,Z3800⟩,⟨⟨(R Z543 u67 67),(R (R (R Z5597 u63 63) u100 100) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1606,Z6869,Z1606,Z1606⟩,Z2741,(R Z4839 u100 100)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5822 u63 63) u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1893,Z7152,Z1893,Z1893⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5356 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z6272,Z1103,Z1103⟩,Z2196,Z3570⟩,⟨⟨(R u1 Z392 1),Z5461,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),Z6636,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2393 126),Z3868⟩,⟨⟨(R u28 Z565 28),(R Z5661 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1692 65),Z6894,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2829,(R (R (R Z4900 u63 63) u117 117) u127 127)⟩,⟨⟨(R u79 Z790 79),Z5960,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1954,Z7283,Z1954,Z1954⟩,Z3317,Z5219⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5386 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z6348,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2244,Z3656⟩,⟨⟨Z461,(R (R Z5487 u63 63) u127 127),Z461,Z461⟩,⟨Z1447,Z6715,Z1447,Z1447⟩,(R (R Z2475 u46 46) u64 64),(R Z4453 u117 117)⟩,⟨⟨(R Z621 u15 15),(R (R Z5702 u100 100) u117 117),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1790 u51 51),Z6935,(R Z1790 u51 51),(R Z1790 u51 51)⟩,(R u57 Z2935 57),Z4941⟩,⟨⟨(R u65 Z854 65),Z6028,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z7520 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3359,(R Z5264 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5416 u63 63) u127 127),Z247,Z247⟩,⟨(R u57 Z1242 57),(R Z6444 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2262,Z3716⟩,⟨⟨Z490,(R Z5523 u100 100),Z490,Z490⟩,⟨(R u62 Z1515 62),Z6759,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R (R u114 (R Z2610 u113 113) 114) u116 116) u122 122),Z4792⟩,⟨⟨Z657,(R (R Z5752 u63 63) u127 127),Z657,Z657⟩,⟨Z1831,Z7059,Z1831,Z1831⟩,(R u62 (R u57 Z2971 57) 62),Z4971⟩,⟨⟨(R u115 (R u84 Z947 84) 115),Z6100,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7834,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3427,(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5340 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z6216,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2164,Z3505⟩,⟨⟨(R u7 Z335 7),(R Z5443 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6576,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2342,Z3823⟩,⟨⟨(R u28 Z549 28),(R (R Z5616 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1614,(R Z6876 u116 116),Z1614,Z1614⟩,(R u62 Z2774 62),(R Z4847 u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z5836 u63 63) u127 127),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7156 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u62 (R u57 Z3129 57) 62),(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z6292,Z1118,Z1118⟩,Z2217,Z3606⟩,⟨⟨(R u65 Z421 65),Z5466,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1395 28),Z6656,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2403,Z3876⟩,⟨⟨Z581,(R Z5670 u100 100),Z581,Z581⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,Z2885,Z4922⟩,⟨⟨Z797,Z5976,Z797,Z797⟩,⟨Z1963,Z7298,Z1963,Z1963⟩,Z3322,Z5227⟩⟩,⟨⟨⟨Z159,Z5390,Z159,Z159⟩,⟨Z1197,Z6368,Z1197,Z1197⟩,Z2249,Z3672⟩,⟨⟨Z473,(R (R Z5493 u63 63) u127 127),Z473,Z473⟩,⟨Z1472,Z6726,Z1472,Z1472⟩,Z2481,Z4735⟩,⟨⟨(R u79 Z629 79),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1819,Z6942,Z1819,Z1819⟩,(R u57 Z2943 57),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z6044,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z2030,Z7799,Z2030,Z2030⟩,Z3376,Z5275⟩⟩,⟨⟨⟨Z269,Z5421,Z269,Z269⟩,⟨(R u121 Z1271 121),Z6464,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2275,Z3737⟩,⟨⟨Z503,Z5551,Z503,Z503⟩,⟨Z1553,Z6786,Z1553,Z1553⟩,(R u115 Z2658 115),Z4800⟩,⟨⟨Z689,Z5766,Z689,Z689⟩,⟨Z1835,Z7064,Z1835,Z1835⟩,(R u57 Z3022 57),(R Z4993 u100 100)⟩,⟨⟨(R u84 Z999 84),Z6120,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u57 Z2095 57),Z3443,(R Z5315 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z6168,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,(R u121 Z2121 121),Z3451⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5429,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),Z6484,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2289 u100 100),Z3756⟩,⟨⟨(R u79 Z520 79),Z5564,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1576 u15 15) u63 63),Z6858,(R (R Z1576 u15 15) u63 63),(R (R Z1576 u15 15) u63 63)⟩,(R (R u115 (R Z2663 u113 113) 115) u116 116),Z4810⟩,⟨⟨(R Z704 u94 94),Z5794,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1844,Z7075,Z1844,Z1844⟩,(R u121 (R u115 Z3058 115) 121),(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5349,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6236,Z1076,Z1076⟩,(R Z2183 u122 122),Z3524⟩,⟨⟨(R u7 Z340 7),(R (R Z5450 u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,(R Z6596 u116 116),Z1353,Z1353⟩,(R u126 Z2380 126),Z3854⟩,⟨⟨Z555,Z5636,Z555,Z555⟩,⟨(R (R Z1656 u94 94) u128 128),Z6886,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u62 Z2792 62),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1931,Z7164,Z1931,Z1931⟩,(R u62 Z3183 62),Z5209⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z6316,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2230,Z3620⟩,⟨⟨(R u65 Z430 65),Z5474,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1404 28),Z6680,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u79 Z2431 79),Z3999⟩,⟨⟨(R Z595 u92 92),(R (R (R Z5679 u63 63) u100 100) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u114 Z1755 114),Z6912,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z2904 u64 64),Z4934⟩,⟨⟨(R u1 Z817 1),Z6000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1976,Z7457,Z1976,Z1976⟩,Z3335,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5400,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1208 u20 20),Z6408,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2255,Z3691⟩,⟨⟨Z481,(R (R Z5507 u63 63) u127 127),Z481,Z481⟩,⟨(R Z1498 u94 94),Z6741,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R Z2503 u128 128),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u79 Z638 79),(R Z5734 u117 117),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1824,(R Z7032 u116 116),Z1824,Z1824⟩,(R u121 Z2956 121),Z4956⟩,⟨⟨(R u114 Z908 114),Z6068,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2047,(R Z7813 u116 116),Z2047,Z2047⟩,Z3386,(R (R Z5291 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5329,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z6184,Z1025,Z1025⟩,(R u121 Z2128 121),Z3471⟩,⟨⟨(R u7 Z303 7),Z5433,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z1299 28),Z6508,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2294 u100 100),Z3762⟩,⟨⟨Z529,(R Z5588 u100 100),Z529,Z529⟩,⟨Z1580,Z6865,Z1580,Z1580⟩,Z2722,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1879,Z7124,Z1879,Z1879⟩,(R u28 Z3091 28),Z5193⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5353 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1084,Z6252,Z1084,Z1084⟩,(R Z2188 u122 122),Z3548⟩,⟨⟨(R u7 Z344 7),Z5456,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z6620,Z1384,Z1384⟩,(R u126 Z2388 126),Z3862⟩,⟨⟨(R u28 Z560 28),Z5650,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),Z6890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 (R u114 Z2816 114) 126),Z4881⟩,⟨⟨(R u79 Z785 79),Z5910,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1949 u46 46),Z7266,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z3198 126),Z5214⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z6336,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2241,Z3647⟩,⟨⟨Z453,(R Z5484 u117 117),Z453,Z453⟩,⟨(R u28 Z1413 28),(R Z6704 u116 116),(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2461,Z4319⟩,⟨⟨Z599,(R (R (R Z5686 u63 63) u100 100) u127 127),Z599,Z599⟩,⟨Z1765,Z6927,Z1765,Z1765⟩,(R Z2928 u128 128),Z4938⟩,⟨⟨(R u65 Z845 65),Z6016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z7481 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5413 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1226 84),Z6428,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2259,Z3712⟩,⟨⟨Z486,Z5513,Z486,Z486⟩,⟨(R u62 Z1509 62),Z6745,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u114 Z2605 114),Z4786⟩,⟨⟨Z652,(R Z5748 u117 117),Z652,Z652⟩,⟨Z1828,Z7048,Z1828,Z1828⟩,(R u121 Z2963 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z941 u20 20) u51 51),Z6083,(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7828 u116 116),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3415,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5337,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,Z6204,Z1044,Z1044⟩,(R Z2159 u46 46),Z3500⟩,⟨⟨(R u7 Z310 7),Z5440,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1322,(R Z6528 u116 116),Z1322,Z1322⟩,(R Z2316 u46 46),Z3801⟩,⟨⟨Z546,(R (R Z5607 u63 63) u127 127),Z546,Z546⟩,⟨Z1609,(R Z6872 u116 116),Z1609,Z1609⟩,Z2743,(R Z4840 u100 100)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5832 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7153,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z5197⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5359 u100 100) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z6276,Z1105,Z1105⟩,Z2198,Z3585⟩,⟨⟨(R u1 Z398 1),Z5462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z6644,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2394 126),Z3873⟩,⟨⟨Z574,(R (R (R Z5662 u63 63) u100 100) u127 127),Z574,Z574⟩,⟨(R u65 Z1694 65),Z6895,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2850 u51 51) u63 63),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u79 Z791 79),Z5964,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1957,Z7284,Z1957,Z1957⟩,Z3318,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5387,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z6352,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2245,Z3658⟩,⟨⟨Z462,(R Z5490 u117 117),Z462,Z462⟩,⟨Z1450,Z6716,Z1450,Z1450⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R Z623 u15 15),(R (R Z5703 u100 100) u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R Z1791 u51 51),Z6937,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u57 Z2936 57),Z4945⟩,⟨⟨Z864,Z6032,Z864,Z864⟩,⟨(R u7 Z1995 7),(R Z7641 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3372,Z5265⟩⟩,⟨⟨⟨Z266,(R (R Z5417 u63 63) u127 127),Z266,Z266⟩,⟨(R u121 Z1265 121),Z6448,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2269,Z3719⟩,⟨⟨Z491,(R (R Z5528 u100 100) u117 117),Z491,Z491⟩,⟨(R u62 Z1518 62),Z6760,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z4795 u117 117)⟩,⟨⟨Z663,Z5754,Z663,Z663⟩,⟨Z1832,Z7061,Z1832,Z1832⟩,(R u62 (R u57 Z2972 57) 62),Z4983⟩,⟨⟨(R u115 (R u84 Z952 84) 115),Z6104,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z2083,Z7843,Z2083,Z2083⟩,Z3428,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6220,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2171,Z3506⟩,⟨⟨(R u7 Z336 7),(R Z5444 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z6580,Z1341,Z1341⟩,Z2344,Z3827⟩,⟨⟨Z551,(R (R Z5624 u63 63) u127 127),Z551,Z551⟩,⟨(R u28 Z1623 28),(R Z6879 u116 116),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u62 Z2780 62),(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨Z758,(R (R Z5837 u63 63) u127 127),Z758,Z758⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z7158,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u62 (R u57 Z3130 57) 62),Z5205⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5365,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),Z6296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2220,Z3609⟩,⟨⟨(R u65 Z422 65),(R Z5469 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1397 28),Z6660,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2412,Z3877⟩,⟨⟨Z583,(R (R (R Z5671 u63 63) u100 100) u127 127),Z583,Z583⟩,⟨Z1723,(R Z6899 u116 116),Z1723,Z1723⟩,Z2888,Z4924⟩,⟨⟨Z800,Z5980,Z800,Z800⟩,⟨Z1966,Z7300,Z1966,Z1966⟩,Z3324,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5393 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),Z6380,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2250,Z3674⟩,⟨⟨Z476,(R Z5503 u117 117),Z476,Z476⟩,⟨Z1487,(R Z6729 u116 116),Z1487,Z1487⟩,Z2485,(R Z4739 u100 100)⟩,⟨⟨Z631,(R (R (R Z5707 u63 63) u100 100) u127 127),Z631,Z631⟩,⟨Z1820,(R Z6957 u116 116),Z1820,Z1820⟩,(R u57 Z2945 57),Z4952⟩,⟨⟨(R u114 Z899 114),Z6048,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z2035,(R Z7801 u116 116),Z2035,Z2035⟩,Z3378,Z5283⟩⟩,⟨⟨⟨Z270,Z5422,Z270,Z270⟩,⟨(R u121 Z1274 121),Z6468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2280,Z3738⟩,⟨⟨(R Z514 u15 15),Z5552,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1554,Z6788,Z1554,Z1554⟩,(R u115 Z2659 115),(R Z4801 u100 100)⟩,⟨⟨(R Z699 u94 94),Z5772,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1836,Z7065,Z1836,Z1836⟩,(R u57 Z3034 57),(R Z4994 u100 100)⟩,⟨⟨(R u84 Z1002 84),Z6124,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2112 121),Z3445,Z5316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z6172,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,(R u121 Z2123 121),Z3458⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5430 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1282,(R Z6488 u116 116),Z1282,Z1282⟩,(R Z2290 u100 100),Z3758⟩,⟨⟨Z522,(R (R Z5565 u63 63) u127 127),Z522,Z522⟩,⟨(R (R Z1577 u15 15) u63 63),Z6859,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,Z2683,Z4811⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5795 u63 63) u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1871,Z7077,Z1871,Z1871⟩,(R u121 (R u115 Z3059 115) 121),Z5040⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5350,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,Z6240,Z1077,Z1077⟩,(R Z2185 u122 122),Z3545⟩,⟨⟨(R u7 Z341 7),(R Z5451 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z6600,Z1358,Z1358⟩,(R u126 Z2382 126),Z3859⟩,⟨⟨(R u28 Z556 28),(R (R Z5637 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6887,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u126 (R u114 Z2809 114) 126),Z4869⟩,⟨⟨(R Z782 u15 15),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1937,(R Z7165 u116 116),Z1937,Z1937⟩,(R u62 Z3192 62),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5372 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z6324,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2236,Z3642⟩,⟨⟨Z436,Z5479,Z436,Z436⟩,⟨(R u28 Z1406 28),(R Z6684 u116 116),(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u79 Z2434 79),Z4197⟩,⟨⟨(R Z596 u92 92),(R (R Z5683 u100 100) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u114 Z1757 114),Z6919,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2914,Z4935⟩,⟨⟨(R u1 Z823 1),Z6004,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),Z7469,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3337,Z5239⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5401,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1219 84),Z6416,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2256,Z3707⟩,⟨⟨Z482,(R (R Z5508 u63 63) u127 127),Z482,Z482⟩,⟨Z1499,Z6742,Z1499,Z1499⟩,(R Z2504 u128 128),Z4768⟩,⟨⟨(R u79 Z641 79),Z5736,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1825,Z7037,Z1825,Z1825⟩,(R u121 Z2957 121),(R Z4962 u117 117)⟩,⟨⟨Z917,Z6076,Z917,Z917⟩,⟨Z2052,Z7823,Z2052,Z2052⟩,Z3388,(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5332,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1027,Z6188,Z1027,Z1027⟩,Z2131,Z3472⟩,⟨⟨(R u7 Z305 7),Z5435,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1300 28),Z6512,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2295,Z3763⟩,⟨⟨Z535,(R Z5591 u100 100),Z535,Z535⟩,⟨(R u79 Z1582 79),Z6866,(R u79 Z1582 79),(R u79 Z1582 79)⟩,Z2731,Z4836⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5815 u63 63) u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1885,Z7146,Z1885,Z1885⟩,(R Z3092 u64 64),Z5194⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5354 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,Z6260,Z1088,Z1088⟩,Z2189,Z3550⟩,⟨⟨Z387,Z5457,Z387,Z387⟩,⟨(R Z1388 u92 92),Z6628,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2390 126),Z3863⟩,⟨⟨(R u28 Z563 28),(R (R Z5651 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1672 1),Z6892,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2825,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R u79 Z787 79),Z5918,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1950 u46 46),Z7267,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 Z3207 126),Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5381 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z6340,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2242,Z3649⟩,⟨⟨Z456,Z5485,Z456,Z456⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6708,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,Z2463,(R (R Z4365 u63 63) u127 127)⟩,⟨⟨Z609,(R Z5691 u100 100),Z609,Z609⟩,⟨Z1787,Z6928,Z1787,Z1787⟩,(R (R Z2930 u116 116) u128 128),Z4939⟩,⟨⟨(R u65 Z849 65),Z6020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z7484 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3355,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6432,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,Z2260,Z3713⟩,⟨⟨Z487,(R Z5517 u117 117),Z487,Z487⟩,⟨(R u62 Z1510 62),(R Z6746 u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R u114 (R Z2607 u113 113) 114) u116 116) u122 122),(R Z4787 u100 100)⟩,⟨⟨Z653,(R (R (R Z5749 u63 63) u117 117) u127 127),Z653,Z653⟩,⟨Z1829,(R Z7051 u116 116),Z1829,Z1829⟩,(R (R u121 (R Z2964 u113 113) 121) u122 122),(R Z4967 u100 100)⟩,⟨⟨(R (R Z942 u20 20) u51 51),Z6092,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z7830 u116 116),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3422,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5338,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,Z6208,Z1046,Z1046⟩,(R Z2161 u46 46),Z3501⟩,⟨⟨(R u7 Z316 7),Z5441,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6532,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2318 u46 46),Z3806⟩,⟨⟨Z547,Z5610,Z547,Z547⟩,⟨(R u28 Z1611 28),Z6874,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2744,(R Z4842 u100 100)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5833 u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z7154,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z5200⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5360 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z6280,Z1108,Z1108⟩,Z2207,Z3586⟩,⟨⟨(R u65 Z415 65),(R (R Z5463 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u92 92),(R Z6648 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2401,Z3874⟩,⟨⟨Z576,(R Z5663 u100 100),Z576,Z576⟩,⟨(R u65 Z1698 65),Z6896,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u79 Z794 79),Z5968,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1961,Z7294,Z1961,Z1961⟩,Z3320,Z5222⟩⟩,⟨⟨⟨Z141,Z5388,Z141,Z141⟩,⟨(R u7 Z1149 7),Z6356,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2247,Z3666⟩,⟨⟨Z467,Z5491,Z467,Z467⟩,⟨Z1461,Z6723,Z1461,Z1461⟩,(R (R Z2478 u46 46) u64 64),Z4595⟩,⟨⟨(R Z625 u15 15),(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u115 Z1805 115),Z6939,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u57 Z2938 57),Z4949⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z6036,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1996 7),Z7701,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3373,Z5266⟩⟩,⟨⟨⟨Z267,Z5418,Z267,Z267⟩,⟨(R u121 Z1268 121),Z6452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2271,Z3733⟩,⟨⟨Z492,(R (R (R Z5531 u63 63) u100 100) u127 127),Z492,Z492⟩,⟨(R u62 Z1519 62),Z6764,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R (R u114 Z2612 114) u116 116) u122 122),Z4797⟩,⟨⟨(R Z677 u46 46),Z5759,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1833,Z7062,Z1833,Z1833⟩,Z3018,Z4989⟩,⟨⟨(R u115 Z958 115),Z6112,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u57 Z2086 57),(R Z7844 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430,Z5313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5342,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6224,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2173,Z3517⟩,⟨⟨(R u7 Z337 7),(R Z5445 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1346 28),Z6584,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2345,Z3829⟩,⟨⟨(R u28 Z552 28),Z5625,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6881 u116 116),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u62 Z2781 62),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z771,Z5850,Z771,Z771⟩,⟨Z1924,Z7159,Z1924,Z1924⟩,(R u62 (R u57 Z3131 57) 62),Z5206⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5366,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z6300,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2222,Z3610⟩,⟨⟨(R u65 Z424 65),Z5470,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1398 28),Z6664,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2425 u15 15) u63 63),Z3878⟩,⟨⟨Z587,(R Z5673 u100 100),Z587,Z587⟩,⟨Z1743,Z6900,Z1743,Z1743⟩,Z2897,(R Z4925 u100 100)⟩,⟨⟨Z803,Z5984,Z803,Z803⟩,⟨Z1971,Z7302,Z1971,Z1971⟩,Z3325,Z5232⟩⟩,⟨⟨⟨Z163,Z5394,Z163,Z163⟩,⟨(R Z1205 u20 20),Z6392,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2252,Z3675⟩,⟨⟨Z477,(R Z5504 u117 117),Z477,Z477⟩,⟨(R Z1495 u94 94),Z6731,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2491,Z4740⟩,⟨⟨Z632,(R (R Z5724 u63 63) u127 127),Z632,Z632⟩,⟨Z1821,(R Z6980 u116 116),Z1821,Z1821⟩,(R u57 Z2947 57),Z4953⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z6052,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z2041,Z7808,Z2041,Z2041⟩,Z3382,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5423,Z293,Z293⟩,⟨(R u121 Z1276 121),Z6472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2281,Z3739⟩,⟨⟨(R Z515 u15 15),(R (R Z5558 u63 63) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1555,(R Z6791 u116 116),Z1555,Z1555⟩,(R (R u115 (R Z2660 u113 113) 115) u116 116),Z4803⟩,⟨⟨(R Z701 u94 94),(R (R Z5773 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1837,Z7069,Z1837,Z1837⟩,(R u121 (R u115 Z3046 115) 121),(R Z4995 u100 100)⟩,⟨⟨(R u84 Z1008 84),Z6128,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2115 121),Z3446,Z5317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5326 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,Z6176,Z1023,Z1023⟩,(R u121 Z2125 121),Z3469⟩,⟨⟨(R Z298 u69 69),(R Z5431 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1288,Z6492,Z1288,Z1288⟩,(R Z2292 u100 100),Z3759⟩,⟨⟨Z523,(R (R (R Z5583 u63 63) u117 117) u127 127),Z523,Z523⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z6861 u116 116),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,(R (R (R Z2689 u20 20) u50 50) u51 51),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5800,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1873,Z7078,Z1873,Z1873⟩,(R u121 Z3060 121),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5351 u63 63) u127 127),Z35,Z35⟩,⟨Z1079,Z6244,Z1079,Z1079⟩,(R Z2186 u122 122),Z3546⟩,⟨⟨(R u7 Z342 7),(R Z5452 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1360,Z6604,Z1360,Z1360⟩,(R u126 Z2384 126),Z3860⟩,⟨⟨Z557,(R Z5648 u117 117),Z557,Z557⟩,⟨Z1659,Z6888,Z1659,Z1659⟩,(R u126 Z2812 126),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R Z783 u15 15),(R (R Z5872 u63 63) u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R Z1945 u46 46),(R Z7168 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z5211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z6328,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2238,Z3644⟩,⟨⟨Z440,(R (R Z5480 u63 63) u127 127),Z440,Z440⟩,⟨(R u28 Z1407 28),Z6688,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R Z2448 u103 103) u127 127),Z4201⟩,⟨⟨(R Z597 u92 92),(R Z5684 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u114 Z1758 114),Z6923,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2920,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),(R Z7472 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351,Z5245⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R (R Z5402 u63 63) u127 127),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u84 Z1221 84),Z6420,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2257,Z3708⟩,⟨⟨Z484,(R Z5509 u100 100),Z484,Z484⟩,⟨(R u62 Z1504 62),Z6743,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2505 u128 128),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z644,(R (R Z5737 u63 63) u127 127),Z644,Z644⟩,⟨Z1826,Z7038,Z1826,Z1826⟩,(R u121 Z2959 121),Z4963⟩,⟨⟨(R Z938 u20 20),Z6080,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2055,Z7824,Z2055,Z2055⟩,Z3390,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5333,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z6192,Z1032,Z1032⟩,Z2136,Z3489⟩,⟨⟨(R u7 Z306 7),Z5436,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1302 28),Z6516,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2310,Z3799⟩,⟨⟨(R u79 Z538 79),(R Z5596 u100 100),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6867 u116 116),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2735,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5816 u63 63) u127 127),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1888,Z7147,Z1888,Z1888⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5195⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5355 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1090,Z6268,Z1090,Z1090⟩,Z2194,Z3566⟩,⟨⟨(R u1 Z389 1),(R Z5460 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),Z6632,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2391 126),Z3866⟩,⟨⟨Z564,(R (R Z5652 u63 63) u127 127),Z564,Z564⟩,⟨(R u65 Z1689 65),Z6893,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2828,Z4887⟩,⟨⟨(R u79 Z788 79),Z5956,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1951,Z7278,Z1951,Z1951⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5383,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6344 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2243,Z3651⟩,⟨⟨Z459,Z5486,Z459,Z459⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6713,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,Z2472,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5692 u63 63) u100 100) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1788 u51 51),Z6933,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R u57 Z2933 57),(R Z4940 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z6024 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z7510 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3357,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5415,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1239 57),Z6440,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2261,Z3715⟩,⟨⟨Z489,(R (R Z5520 u63 63) u127 127),Z489,Z489⟩,⟨(R u62 Z1513 62),Z6748,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R (R u114 (R Z2608 u113 113) 114) u116 116) u122 122),Z4790⟩,⟨⟨Z654,Z5750,Z654,Z654⟩,⟨Z1830,Z7055,Z1830,Z1830⟩,(R u62 (R u57 Z2966 57) 62),Z4968⟩,⟨⟨(R Z943 u51 51),(R Z6096 u116 116),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7833,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3425,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5339 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,Z6212,Z1049,Z1049⟩,(R Z2162 u46 46),Z3503⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5442 u63 63) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6572,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2320 u46 46),Z3818⟩,⟨⟨Z548,Z5615,Z548,Z548⟩,⟨(R u28 Z1612 28),Z6875,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2772,(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z7155,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3124,Z5201⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5361 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z6284,Z1114,Z1114⟩,Z2212,Z3589⟩,⟨⟨(R u65 Z418 65),Z5465,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z6652,Z1393,Z1393⟩,Z2402,Z3875⟩,⟨⟨Z577,(R Z5665 u100 100),Z577,Z577⟩,⟨(R u65 Z1703 65),Z6897,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2878,Z4921⟩,⟨⟨Z796,Z5972,Z796,Z796⟩,⟨Z1962,Z7296,Z1962,Z1962⟩,Z3321,(R Z5223 u100 100)⟩⟩,⟨⟨⟨Z152,(R (R Z5389 u63 63) u127 127),Z152,Z152⟩,⟨Z1182,Z6360,Z1182,Z1182⟩,Z2248,Z3670⟩,⟨⟨Z470,Z5492,Z470,Z470⟩,⟨Z1470,Z6725,Z1470,Z1470⟩,(R (R Z2480 u46 46) u64 64),Z4734⟩,⟨⟨(R u79 Z628 79),(R Z5705 u100 100),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6941,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u57 Z2940 57),Z4950⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z6040,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u7 Z1997 7),Z7798,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3375,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,Z5420,Z268,Z268⟩,⟨(R u121 Z1270 121),Z6460,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2272,Z3735⟩,⟨⟨Z493,Z5534,Z493,Z493⟩,⟨(R u62 Z1520 62),(R Z6777 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u115 Z2657 115),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z683,(R (R Z5760 u63 63) u127 127),Z683,Z683⟩,⟨Z1834,Z7063,Z1834,Z1834⟩,(R u57 Z3021 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u84 Z997 84),Z6116,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2089 57),(R Z7846 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5344,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6228 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2177,Z3519⟩,⟨⟨(R u7 Z338 7),(R Z5446 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1347 28),Z6588,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2346,Z3830⟩,⟨⟨Z553,Z5630,Z553,Z553⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6884,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u62 Z2786 62),Z4861⟩,⟨⟨Z777,(R (R Z5852 u63 63) u127 127),Z777,Z777⟩,⟨Z1925,(R Z7161 u116 116),Z1925,Z1925⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5369 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z6304,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2223,Z3611⟩,⟨⟨(R u65 Z427 65),Z5471,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1400 28),(R Z6668 u116 116),(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R (R Z2427 u15 15) u63 63),Z3879⟩,⟨⟨Z590,(R (R Z5676 u100 100) u117 117),Z590,Z590⟩,⟨(R u114 Z1744 114),Z6909,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R Z2899 u64 64),Z4929⟩,⟨⟨Z811,Z5988,Z811,Z811⟩,⟨Z1974,Z7303,Z1974,Z1974⟩,Z3326,Z5233⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5396 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1206,Z6400,Z1206,Z1206⟩,Z2253,Z3677⟩,⟨⟨Z478,(R (R (R Z5505 u63 63) u117 117) u127 127),Z478,Z478⟩,⟨(R Z1496 u94 94),Z6732,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2495,Z4742⟩,⟨⟨Z635,Z5730,Z635,Z635⟩,⟨Z1822,(R Z6990 u116 116),Z1822,Z1822⟩,(R u57 Z2948 57),(R Z4954 u100 100)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z6056,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z2042,Z7809,Z2042,Z2042⟩,Z3384,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5427 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),Z6476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2284,Z3753⟩,⟨⟨(R Z518 u15 15),Z5559,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1558,Z6856,Z1558,Z1558⟩,(R (R u115 (R Z2661 u113 113) 115) u116 116),Z4806⟩,⟨⟨(R Z702 u94 94),(R (R Z5788 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1838,Z7071,Z1838,Z1838⟩,(R u121 Z3047 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z6136,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R u121 Z2117 121),Z3447,Z5320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22026 ok22026)
