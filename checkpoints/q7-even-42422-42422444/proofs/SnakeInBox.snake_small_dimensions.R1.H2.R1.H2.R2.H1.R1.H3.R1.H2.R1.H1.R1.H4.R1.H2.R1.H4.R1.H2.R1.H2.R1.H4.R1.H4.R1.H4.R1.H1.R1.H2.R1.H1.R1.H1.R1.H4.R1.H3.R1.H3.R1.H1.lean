import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s26608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 8855274923874838855732) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 7969786163542802956324) (lf 15235326147) (lf 15235326147)) (lf 135805324288167)) (node (node (lf 1400971) (lf 1053928084040663068) (lf 1400971) (lf 1400971)) (node (lf 10847144912193109417990) (lf 119859250413626) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8117504253868195217548) (lf 1941709)) (node (node (lf 10134659219) (lf 1008926172627337306) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 9150566961834990714964) (lf 4228243499) (lf 4228243499)) (lf 1761367) (lf 8121147495)) (node (node (lf 5972893719) (lf 9150422815860589019164) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974220062870) (lf 7010429357724455305228) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101305045) (lf 3277083))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 8855355988668131672116) (lf 123705863938201) (lf 123705863938201)) (node (lf 954875284410613892) (lf 7453340386469849055280) (lf 954875284410613892) (lf 954875284410613892)) (lf 66528037642343)) (node (node (lf 7527046286980775231620) (lf 12080701492) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637815461) (lf 8486484160886587736122) (lf 15637815461) (lf 15637815461)) (lf 14027448523) (lf 16175194287)) (node (node (lf 46732801122309) (lf 7822194189957278826520) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703085) (lf 9150666044325327929434) (lf 7583703085) (lf 7583703085)) (lf 9076770979996205891734) (lf 8121147497)) (node (node (lf 972865490711134356) (lf 7527082324569524437036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 32439015923739) (lf 7969714092754625363980) (lf 32439015923739) (lf 32439015923739)) (lf 53332689952801) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 9150620987438333214772) (lf 11208532131) (lf 11208532131)) (lf 1663051) (lf 59930564976683)) (node (node (lf 1302667) (lf 1008908580441292858) (lf 1302667) (lf 1302667)) (node (lf 90068884532267569981440010) (lf 128657088397396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1080987069898670284) (lf 13577312605488242360368)) (node (node (lf 117110136283269) (lf 126454038577176) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 972865488697360416) (lf 12148170899) (lf 12148170899)) (lf 123709622509781) (lf 16510730430)) (node (node (lf 8043492070650799079562) (lf 112161729380396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124061) (lf 7674755343157132083220) (lf 4094124061) (lf 4094124061)) (lf 1892579) (lf 3408193))) (node (node (node (lf 1122313) (lf 136348770959367) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 9150503894947532996662) (lf 12148056227) (lf 12148056227)) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 5436088337) (lf 16643981323) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651620) (lf 128658296356966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14698569923) (lf 1007735)) (node (node (lf 118207768879251) (lf 6715389547731715719196) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405351) (lf 7010510420318724866056) (lf 3691405351) (lf 3691405351)) (lf 1794139) (lf 3326217)) (node (node (lf 990879889489084564) (lf 9150620983040286703660) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516145) (lf 7010555466210603302938) (lf 516145) (lf 516145)) (lf 1892455) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3244383) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 7453250308979743342630) (lf 14161633475) (lf 14161633475)) (lf 127008828350631)) (node (node (lf 42333143932933) (lf 819749699509993516) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282355879) (lf 7822338323837052616762) (lf 12282355879) (lf 12282355879)) (lf 8707854109071898083468) (lf 62129856929895)) (node (node (lf 10403111059) (lf 1053965467436007520) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150666041026793046100) (lf 7449600047) (lf 7449600047)) (lf 52232641470535) (lf 7986667575)) (node (node (lf 5972959257) (lf 9150503880653881835548) (lf 5972959257) (lf 5972959257)) (node (lf 991287) (lf 7674512144379207122956) (lf 991287) (lf 991287)) (lf 14832803997) (lf 3391773))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 8264866511433774596240) (lf 8855392017465150701620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12027736546106338197510) (lf 197920146980969)) (node (node (lf 253963) (lf 837769595577647158) (lf 253963) (lf 253963)) (node (lf 127555161342116) (lf 9150620990736868098106) (lf 127555161342116) (lf 127555161342116)) (lf 16040714443) (lf 16040911055)) (node (node (lf 99516339626131) (lf 7527082313574408159256) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 9150666053121420951658) (lf 16174686383) (lf 16174686383)) (lf 53332287348821) (lf 16712122600)) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 6494019602851450667020) (lf 105015911276715) (lf 105015911276715)) (lf 123709890961569) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 11476983971) (lf 8633913996089433210934) (lf 11476983971) (lf 11476983971)) (lf 99740291179273090748661770) (lf 109412288176133265261609002)) (node (node (lf 1695879) (lf 1116994971498381370) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 123159664394326) (lf 129205167022243) (lf 129205167022243)) (lf 1080987069898653840) (lf 132507192074417)) (node (node (lf 7822230218758660702340) (lf 8855355973274968883224) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 972881981371777086) (lf 12550824099) (lf 12550824099)) (lf 123709622509721) (lf 3162371)) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 7010528442413815775254) (lf 4094074925) (lf 4094074925)) (lf 15772475619) (lf 3162439))) (node (node (node (lf 1188963496369373188) (lf 819738704393715736) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12148056197) (lf 9150539923744552026166) (lf 12148056197) (lf 12148056197)) (lf 42336231399437) (lf 7315742797)) (node (node (lf 11879456909) (lf 1008918476045942860) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 136355548954736) (lf 97318390292645) (lf 97318390292645)) (lf 12544308436063486623764) (lf 111830139851395718072385586)) (node (node (lf 118209782145171) (lf 9150359765465805717532) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 7305766411889671651336) (lf 34638307581975) (lf 34638307581975)) (lf 12765696388194831515674) (lf 3244303)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 6494019613846566944800) (lf 499745) (lf 499745)) (lf 61029942616103) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 128654940913716) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459208065340948484) (lf 7453277332776530870314) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 135805189808295)) (node (node (lf 112711552868493) (lf 963864887586111532) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 9150503897146556252218) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6376005711) (lf 13503521126143398363182)) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 9150593984532266614870) (lf 16040468655) (lf 16040468655)) (lf 119311441748167) (lf 16712130743)) (node (node (lf 119307280507029) (lf 8486484144393913319452) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120606745) (lf 8781316788803793485836) (lf 8120606745) (lf 8120606745)) (lf 53332690001951) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837687255184) (lf 8265123228703135580212) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 127007486173379) (lf 136905372803303)) (node (node (lf 647199) (lf 1035927979182309430) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (lf 12396644407632502292496) (lf 62129856913489)) (node (node (lf 99516339658901) (lf 7896026202248525037592) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686353) (lf 720652914447876108) (lf 16174686353) (lf 16174686353)) (lf 53332287348761) (lf 1007723)) (node (node (lf 85232590957989897410068490) (lf 7896026213243641315372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 8560054939110678544396) (lf 104466155454634) (lf 104466155454634)) (lf 123709823844512) (lf 3391803))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 7600842271574581133446) (lf 15033524320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633913990596238000266) (lf 123159932829786) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6107619411) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 9150548914451132366872) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187605) (lf 5460866824533992112136) (lf 3557187605) (lf 3557187605)) (lf 136903762026649) (lf 3252619)) (node (node (lf 18143888187405) (lf 8633995055385167888428) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 8560145016600784257046) (lf 4228341815) (lf 4228341815)) (lf 15772442787) (lf 3293511))) (node (node (node (lf 684626317392527492) (lf 1116976279800709144) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12148121765) (lf 8486484158687564480566) (lf 12148121765) (lf 12148121765)) (lf 114912724082885) (lf 7315497005)) (node (node (lf 14026940553) (lf 1117004867103031372) (lf 14026940553) (lf 14026940553)) (node (lf 1062944631225090188) (lf 8486484170782192386124) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 121510599237829) (lf 1859795)) (node (node (lf 7896026202252887867526) (lf 8486313007608072929308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 7674755336560062316552) (lf 105015642742935) (lf 105015642742935)) (lf 120960977617050) (lf 3162391)) (node (node (lf 6375612447) (lf 8043600170231632674868) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 8781442900588476366880) (lf 4765294659) (lf 4765294659)) (lf 61029808136231) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 7896125296833490157620) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867589) (lf 7453340383171314171946) (lf 14295867589) (lf 14295867589)) (lf 9076843046387410583718)) (node (node (lf 6346382602072256233604) (lf 1053936880133685292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 8265105217603160948794) (lf 11879637129) (lf 11879637129)) (lf 7449731147) (lf 132507192090799)) (node (node (lf 29139004497941) (lf 6641530511643681980440) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 8486511200076538052698) (lf 12819226791) (lf 12819226791)) (lf 135804116066455) (lf 16577781975)) (node (node (lf 88520954912905) (lf 9150666010240467468316) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064422427) (lf 5903651734897633214476) (lf 33539064422427) (lf 33539064422427)) (lf 12913148743045081579550) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 3422855203) (lf 9150566944242804670516) (lf 3422855203) (lf 3422855203)) (lf 1035941177349128326) (lf 1974505)) (node (node (lf 1187975) (lf 12483387450) (lf 1187975) (lf 1187975)) (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 132506252353741) (lf 62129454063665)) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 972858891627593748) (lf 3959873587) (lf 3959873587)) (lf 66526426865689) (lf 1941725)) (node (node (lf 120409073885339) (lf 7527109346167288709164) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 8560145011103226118156) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859683) (lf 3522875))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 1315079680977813508) (lf 131953610063926) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 8634004080183119200394) (lf 129207851638955)) (node (node (lf 2214731785) (lf 15704612970) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 136354072559706) (lf 33538393350187) (lf 33538393350187)) (lf 14295916691) (lf 1085498367650955440)) (node (node (lf 84023517546404981246148614) (lf 9150620972045170425880) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162708) (lf 7674476113383164837896) (lf 12148162708) (lf 12148162708)) (lf 9150593986187843240088) (lf 3211529)) (node (node (lf 88521223397525) (lf 9150539918246993887276) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 7969930271034297679894) (lf 12819325087) (lf 12819325087)) (lf 129757943185572) (lf 3244363))) (node (node (node (lf 352267) (lf 954848892238331932) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 9150620988537844842550) (lf 56628540203047) (lf 56628540203047)) (lf 121510062301381) (lf 15906726061)) (node (node (lf 7674638256168252833928) (lf 1053958870366240852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 9150639015030982262860) (lf 3288719399) (lf 3288719399)) (lf 990910679573217476) (lf 991349)) (node (node (lf 18143619768329) (lf 6863008536317934354460) (lf 18143619768329) (lf 18143619768329)) (node (lf 855784546461073558) (lf 6051198665889813790732) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305051) (lf 3326231)) (node (node (lf 4228112407) (lf 8855256909476329340980) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 7010528450110397169700) (lf 6644359235) (lf 6644359235)) (lf 128108608643239) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 9150422829054728552500) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8560081973902582349860) (lf 13624729795) (lf 13624729795)) (lf 128108608413863)) (node (node (lf 1663115) (lf 1080949681804935196) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 126456320278586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707800064226900869260) (lf 1941677)) (node (node (lf 10403094675) (lf 1035947770391609434) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 8121147479)) (node (node (lf 2214797333) (lf 126454307012636) (lf 2214797333) (lf 2214797333)) (node (lf 450613) (lf 7231790286609372577804) (lf 450613) (lf 450613)) (lf 15101305037) (lf 3293467))) (node (node (node (lf 1335431) (lf 3441003) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 9150503893848021368884) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 8560262132181328658494) (lf 1630279) (lf 1630279)) (lf 197919610052710)) (node (node (lf 253969) (lf 12080734260) (lf 253969) (lf 253969)) (node (lf 15637717129) (lf 8634058113476532584506) (lf 15637717129) (lf 15637717129)) (lf 14027448519) (lf 16040943847)) (node (node (lf 86321931657363) (lf 9150359763266782461976) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 9150621011627589025888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1108004270018969750) (lf 8121032793)) (node (node (lf 972861642219094152) (lf 7822230229749414133804) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665770) (lf 7010501415318493364236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1585320401457315872) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 11476967587) (lf 9150666023434607001652) (lf 11476967587) (lf 11476967587)) (lf 58829174317131) (lf 61030076604459)) (node (node (lf 1433739) (lf 1035930178205564986) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 1008921229322190992) (lf 13577312604388730732592)) (node (node (lf 6641530511650192507012) (lf 128653061865496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550856883) (lf 972867687720615972) (lf 12550856883) (lf 12550856883)) (lf 136903762043093) (lf 2015422)) (node (node (lf 8043618172539944263818) (lf 119858310889516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499765) (lf 7969930269934786052116) (lf 499765) (lf 499765)) (lf 1925347) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 774702708119928856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 8265096208204882935862) (lf 12148121765) (lf 12148121765)) (lf 44535388921925) (lf 1071985919098699946)) (node (node (lf 5436219409) (lf 16644137080) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651596) (lf 136354877866086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14698569875) (lf 974931)) (node (node (lf 100615985504407) (lf 6862963500321660567580) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309031) (lf 7010528434717234380808) (lf 4228309031) (lf 4228309031)) (lf 52232909840411) (lf 3195149)) (node (node (lf 990879889489084556) (lf 8855491092258906521644) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516129) (lf 7453340374375221149722) (lf 516129) (lf 516129)) (lf 61029942616163) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 7453376409769309945894) (lf 15235375299) (lf 15235375299)) (lf 135805726941383)) (node (node (lf 42334217805837) (lf 837764098019508268) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503581351) (lf 8265060181606887161914) (lf 15503581351) (lf 15503581351)) (lf 1695823) (lf 13503521126143666995246)) (node (node (lf 12013723795) (lf 1117015862219309152) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8486484176279750525014) (lf 11879702699) (lf 11879702699)) (lf 65427317907527) (lf 2040055)) (node (node (lf 5972893705) (lf 9150539909450900865052) (lf 5972893705) (lf 5972893705)) (node (lf 8120623129) (lf 7969660049559096819724) (lf 8120623129) (lf 8120623129)) (lf 14832738461) (lf 3440925))) (node (node (node (lf 1335443) (lf 3260783) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505688) (lf 9150539922645040398388) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12027736550504384708614) (lf 16175145191)) (node (node (lf 385035) (lf 12214919222) (lf 385035) (lf 385035)) (node (lf 127554490237064) (lf 8855491099955487916090) (lf 127554490237064) (lf 127554490237064)) (lf 16040714439) (lf 16040911023)) (node (node (lf 117108525670547) (lf 7822230218754297856024) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 666609718516678668) (lf 11879686289) (lf 11879686289)) (lf 66526426882133) (lf 16712122584)) (node (node (lf 50031738724379) (lf 6863008545114027376684) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276699) (lf 7010528436916257636364) (lf 105015911276699) (lf 105015911276699)) (lf 123709890896033) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (lf 99740291233317385855918090) (lf 109412288176133265261412394)) (node (node (lf 1433759) (lf 13691347020) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 128657222615126) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1728595) (lf 132507191877809)) (node (node (lf 7822230220957683957892) (lf 9150503878454858579992) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 972886379418288198) (lf 12550824083) (lf 12550824083)) (lf 136903762043033) (lf 3187075)) (node (node (lf 18143888236565) (lf 136350985551916) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094074909) (lf 7453250300183650320406) (lf 4094074909) (lf 4094074909)) (lf 15504007363) (lf 3211591))) (node (node (node (lf 1188963496839159814) (lf 10201653272) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1482917) (lf 8043744286519220420662) (lf 1482917) (lf 1482917)) (lf 44535388872717) (lf 7315742765)) (node (node (lf 14026940557) (lf 1035940073810214988) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577741) (lf 8855392030659290234956) (lf 130304007577741) (lf 130304007577741)) (lf 12544308434414017740820) (lf 2023651)) (node (node (lf 118209782210711) (lf 6715425576528734748700) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841255) (lf 7453340364479616499720) (lf 105015642841255) (lf 105015642841255)) (lf 121510733439179) (lf 3260687)) (node (node (lf 2214846491) (lf 7527091336166825705524) (lf 2214846491) (lf 2214846491)) (node (lf 401441) (lf 7453250305681208459296) (lf 401441) (lf 401441)) (lf 65427989127239) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 131953475846196) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 7969786166841337839658) (lf 117111747289283) (lf 117111747289283)) (lf 9076870068535266394310)) (node (node (lf 95118293049477) (lf 981879286095626284) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 8265096210403906191418) (lf 11879637157) (lf 11879637157)) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 7748434236364146507923) (lf 1117021359777448042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 9150621006130030886998) (lf 11745452199) (lf 11745452199)) (lf 135804250415303) (lf 2023655)) (node (node (lf 88520954929289) (lf 9150593952646429409308) (lf 88520954929289) (lf 88520954929289)) (node (lf 991257) (lf 7231799293808627335180) (lf 991257) (lf 991257)) (lf 105784551419033653416149022) (lf 3162407))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 8486484157588052852788) (lf 1335331) (lf 1335331)) (lf 127008023044291) (lf 16175145191)) (node (node (lf 647215) (lf 1053942377691824182) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 119860458373196) (lf 32438747504683) (lf 32438747504683)) (lf 12396716465226540220432) (lf 62129856913457)) (node (node (lf 117108525703317) (lf 9150404799263056248856) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026328720) (lf 972854493581082636) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66526426882073) (lf 1007707)) (node (node (lf 120407194837147) (lf 8855256905078282829868) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454618) (lf 7010555458514021908492) (lf 104466155454618) (lf 104466155454618)) (lf 123709823778976) (lf 3440955))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 123157516910646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 129206509461699) (lf 131407411962059)) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 126458467762266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14430150867) (lf 1085498367919587536)) (node (node (lf 47832447000599) (lf 8486484142194890063896) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 7010393326728413020168) (lf 3557072917) (lf 3557072917)) (lf 136904298930329) (lf 3318163)) (node (node (lf 10478020867438799962132) (lf 8855355984270085161004) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228341807) (lf 7453367393773962166294) (lf 4228341807) (lf 4228341807)) (lf 15638225093) (lf 3342663))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 1138699) (lf 1138699)) (node (lf 11611185285) (lf 9150566945342316298294) (lf 11611185285) (lf 11611185285)) (lf 130306155323595) (lf 16175177963)) (node (node (lf 11879587985) (lf 963886877818667092) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 9150566957436944203852) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 121510599237781) (lf 1859763)) (node (node (lf 7896026205551489900678) (lf 8633886960198017777692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 5534689831825006821388) (lf 135802505322663) (lf 135802505322663)) (lf 120960977551514) (lf 3227927)) (node (node (lf 2080595991) (lf 8264961099116549947444) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 7969876233336327274528) (lf 5033730115) (lf 5033730115)) (lf 65427854647335) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 123705863954589) (lf 8043699249423435006004) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 8560145027595900534826) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266164902)) (node (node (lf 7526974222789667537028) (lf 1080958477897957420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637815463) (lf 8855401027962940342330) (lf 15637815463) (lf 15637815463)) (lf 6375989319) (lf 16175194343)) (node (node (lf 46731190542357) (lf 8633778871607937433624) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 8855473103149164445786) (lf 16040452263) (lf 16040452263)) (lf 1108004270019068102) (lf 16577781943)) (node (node (lf 119307280490633) (lf 6715425585324827770924) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 6272586616372495335436) (lf 34638576115755) (lf 34638576115755)) (lf 1843297) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 8855446060660679245876) (lf 2886000675) (lf 2886000675)) (lf 1035945575395639430) (lf 2040041)) (node (node (lf 1302673) (lf 918836587893719098) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 123709085556881) (lf 13577312605488510992464)) (node (node (lf 99516339626117) (lf 117657945423896) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 720658412006014998) (lf 12282405043) (lf 12282405043)) (lf 66526963769369) (lf 1933532)) (node (node (lf 120409073901723) (lf 8633913990591875072044) (lf 120409073901723) (lf 120409073901723)) (node (lf 499771) (lf 7969687075554907602964) (lf 499771) (lf 499771)) (lf 7181492323) (lf 3244351))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 136351656640566) (lf 11611185315) (lf 11611185315)) (lf 8634058124478226456714) (lf 1071986469458690250)) (node (node (lf 3288473609) (lf 16107266160) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 128657893703776) (lf 26941055131661) (lf 26941055131661)) (lf 14698602707) (lf 1085497268139327664)) (node (node (lf 84023517546408279848181766) (lf 9150638986443679940632) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517749035156) (lf 7010438362724686807048) (lf 99517749035156) (lf 99517749035156)) (lf 1117012018962530456) (lf 3227913)) (node (node (lf 88521223397517) (lf 8855401020266358947884) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 7453205266386399789082) (lf 12819292335) (lf 12819292335)) (lf 127558517031076) (lf 3260747))) (node (node (node (lf 614411) (lf 963856091493089308) (lf 614411) (lf 614411)) (node (lf 10846928735012479320070) (lf 9150639002936354357302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 130306155323589) (lf 1974509)) (node (node (lf 1204243) (lf 1080980468130512980) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 9150666036628746534988) (lf 4228259887) (lf 4228259887)) (lf 990910679573217428) (lf 958549)) (node (node (lf 2214797335) (lf 9150404801462079504412) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974220161190) (lf 6124985642184786214924) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832853205) (lf 3162395)) (node (node (lf 6375596055) (lf 9150404814656219037748) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7969759141945038684196) (lf 13356277955) (lf 13356277955)) (lf 131407277777095) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 112162266251316) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 8560145024297365651492) (lf 14161600707) (lf 14161600707)) (lf 131407143526599)) (node (node (lf 1155085) (lf 1116978478823964700) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 131953878499386) (lf 12282290339) (lf 12282290339)) (lf 8707854109071898132620) (lf 15906480301)) (node (node (lf 12013707411) (lf 1053962168901124186) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 9150621005030519259220) (lf 4228243495) (lf 4228243495)) (lf 52232775720983) (lf 8121147447)) (node (node (lf 2214797321) (lf 131951865233436) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 7305577262904345001996) (lf 8120623157) (lf 8120623157)) (lf 15101304989) (lf 3326235))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 8265096207105371308084) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687883331) (lf 8781560015069509140550) (lf 56630687883331) (lf 56630687883331)) (lf 197920146923622)) (node (node (lf 385041) (lf 1080962875944468532) (lf 385041) (lf 385041)) (node (lf 15637815433) (lf 9150566947541339553850) (lf 15637815433) (lf 15637815433)) (lf 16040730831) (lf 16040943823)) (node (node (lf 99516071190675) (lf 6715425574329711493144) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 9150666047623862812768) (lf 11879702701) (lf 11879702701)) (lf 1108003719927611542) (lf 13872496543863466164312)) (node (node (lf 972865490711134344) (lf 8633886968994110799916) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94905178124558541550665754) (lf 7969732107153134878732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1585320401054597152) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 102266795671606) (lf 12013838499) (lf 12013838499)) (lf 58829979623499) (lf 58830516477995)) (node (node (lf 1695883) (lf 1053944576715079738) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 136353669906516) (lf 129204227498147) (lf 129204227498147)) (lf 1080978823360118928) (lf 132507192107217)) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388643) (lf 972868787232243750) (lf 12282388643) (lf 12282388643)) (lf 119311441764505) (lf 1949886)) (node (node (lf 8043618171440365453450) (lf 126455380754476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 499757) (lf 8560009908611962896406) (lf 499757) (lf 499757)) (lf 1859779) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 810731504870522904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 8486457137089800208438) (lf 11611185285) (lf 11611185285)) (lf 59928820162635) (lf 1941613)) (node (node (lf 9731940489) (lf 954875280517398604) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238057828838834188) (lf 131957099724906) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8043744303020015894674) (lf 974899)) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309015) (lf 7305676339897124077576) (lf 4228309015) (lf 4228309015)) (lf 12765696389844703002698) (lf 3162383)) (node (node (lf 990878240020267148) (lf 9150638997438796218412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228259873) (lf 8560262112390119358490) (lf 4228259873) (lf 4228259873)) (lf 57731273482311) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 18143888220177) (lf 123157382692916) (lf 18143888220177) (lf 18143888220177)) (node (lf 8338874188302428700867) (lf 8781559997477323096102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805726941351)) (node (node (lf 81000834017453136398098442) (lf 11543863340) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15503646887) (lf 8633995063081749282874) (lf 15503646887) (lf 15503646887)) (lf 5436465227) (lf 110620845065368920025317422)) (node (node (lf 14161207443) (lf 1053968765970890854) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8855419057754612645974) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 16712130791)) (node (node (lf 88520954929301) (lf 8265105201110486532124) (lf 88520954929301) (lf 88520954929301)) (node (lf 434201) (lf 666609716973174796) (lf 434201) (lf 434201)) (lf 53332690034775) (lf 3490077))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 1008894837821505680) (lf 8486466143189543338036) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12027736550504854511622) (lf 16712016103)) (node (node (lf 385031) (lf 918834388870463542) (lf 385031) (lf 385031)) (node (lf 127555161342088) (lf 9150639005135377612858) (lf 127555161342088) (lf 127555161342088)) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 117110136283283) (lf 9150395792063801491480) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 666609718919331852) (lf 16174686381) (lf 16174686381)) (lf 48934106603545) (lf 136905708339416)) (node (node (lf 50031738740763) (lf 7527091331768779194412) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 7453250294686092181516) (lf 105015911211163) (lf 105015911211163)) (lf 123709622460577) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (lf 99740291233317385788735498) (lf 109412288167125515646877738)) (node (node (lf 1695903) (lf 14228217940) (lf 1695903) (lf 1695903)) (node (lf 8633859947400709554314) (lf 131955757547606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5839167571) (lf 132507057856721)) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 972891876976427088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 136904298930389) (lf 3195139)) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009373) (lf 7010555464011580047382) (lf 4094009373) (lf 4094009373)) (lf 15504007331) (lf 3227975))) (node (node (node (lf 10268778629) (lf 10201686040) (lf 10268778629) (lf 10268778629)) (node (lf 1351813) (lf 8486466144289054965814) (lf 1351813) (lf 1351813)) (lf 12249124497688531386436) (lf 7584194637)) (node (node (lf 10805715081) (lf 1053954472319729740) (lf 10805715081) (lf 10805715081)) (node (lf 792728653582860428) (lf 9150539935839179931724) (lf 792728653582860428) (lf 792728653582860428)) (lf 12544308436063486509076) (lf 2023635)) (node (node (lf 6715326495144419672198) (lf 6862999529118679597084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 7453367386077380771848) (lf 105015642841239) (lf 105015642841239)) (lf 121510733373595) (lf 3293455)) (node (node (lf 2214846487) (lf 7822239241346715402292) (lf 2214846487) (lf 2214846487)) (node (lf 1441185969645944864) (lf 7969759139746015428640) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 57731273252903) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 136351522422836) (lf 6509830173) (lf 6509830173)) (node (lf 13758931139) (lf 8560081977201117233194) (lf 13758931139) (lf 13758931139)) (lf 9076870068535266394278)) (node (node (lf 112711552835717) (lf 1008900883859898412) (lf 112711552835717) (lf 112711552835717)) (node (lf 11208532105) (lf 8855392020763685584954) (lf 11208532105) (lf 11208532105)) (lf 5302214727) (lf 132507192090855)) (node (node (lf 1220629) (lf 1117024658312331376) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150639020528540401750) (lf 12819226795) (lf 12819226795)) (lf 119311441649815) (lf 2023639)) (node (node (lf 119307817394327) (lf 9150620974244193681436) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 7453160222693544607756) (lf 1531963) (lf 1531963)) (lf 12913153249393756454942) (lf 3211559))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 8634058110177997701172) (lf 2617548835) (lf 2617548835)) (lf 127008023109831) (lf 16712016103)) (node (node (lf 81605370723245044590002182) (lf 1080963975456096310) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32438613270563) (lf 131955086458956) (lf 32438613270563) (lf 32438613270563)) (lf 101553901350691461298487312) (lf 62129856716849)) (node (node (lf 99516071190661) (lf 9150422813661565763608) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 1044912087619141644) (lf 1466419) (lf 1466419)) (lf 66526963769429) (lf 1007675)) (node (node (lf 102814874558611) (lf 9150404810258172526636) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155389082) (lf 7969786150348663422988) (lf 104466155389082) (lf 104466155389082)) (lf 123709555343520) (lf 3473723))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (lf 129207314768067) (lf 131407411962027)) (node (node (lf 1140957193) (lf 15435874315) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 14698586323) (lf 1085498367919587504)) (node (node (lf 84022336846697872777953286) (lf 9150566928849641881624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 7231754255613330292744) (lf 99517816152213) (lf 99517816152213)) (lf 1117015867454570708) (lf 3482023)) (node (node (lf 10478020867438799962124) (lf 9150503889449974857772) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11732412989545260630046) (lf 7674728322658879438870) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15235326117) (lf 3162443))) (node (node (node (lf 106507) (lf 819740903416971292) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 8486511180285328752694) (lf 12148056197) (lf 12148056197)) (lf 114912724082829) (lf 1941739)) (node (node (lf 14027071633) (lf 981901276328181844) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 9150621000632472748108) (lf 1433647) (lf 1433647)) (lf 119311307415701) (lf 1728691)) (node (node (lf 7896026205551422750854) (lf 8855247889082935050268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 5682263784414951669772) (lf 135802505322647) (lf 135802505322647)) (lf 990912328639266970) (lf 3277079)) (node (node (lf 4228112411) (lf 8486322028001467220020) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 7969903254934091546656) (lf 5033746499) (lf 5033746499)) (lf 108203214782563847118798886) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 8486421107193269551156) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931077) (lf 8560262121186212380714) (lf 13758931077) (lf 13758931077)) (lf 9076870067985174806694)) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637733513) (lf 9150548933142830039098) (lf 15637733513) (lf 15637733513)) (lf 7449731143) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 9150287705672744402968) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 9150621008329054142554) (lf 16040583343) (lf 16040583343)) (lf 972895731106496662) (lf 16577650871)) (node (node (lf 119307817394313) (lf 6862999537914772619308) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115739) (lf 7969687071156861091852) (lf 34638576115739) (lf 34638576115739)) (lf 53332690018385) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 3422871587) (lf 9150593965840568942644) (lf 3422871587) (lf 3422871587)) (lf 1035945575865442438) (lf 1925227)) (node (node (lf 1433745) (lf 954865384912748602) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 123159530176596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 132505178579089) (lf 13577312605488510992432)) (node (node (lf 117108525670533) (lf 119856968712216) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 909809595953266710) (lf 12550840499) (lf 12550840499)) (lf 12691792317210438565912) (lf 16577847487)) (node (node (lf 120409073868947) (lf 8855274919476792344620) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 7969714097152671875092) (lf 4094124085) (lf 4094124085)) (lf 6913024067) (lf 3277119))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 1351843) (lf 8265060179407863906358) (lf 1351843) (lf 1351843)) (lf 8634058123378647646346) (lf 1071986469458690218)) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 131956428636256) (lf 24741897609229) (lf 24741897609229)) (lf 14430134467) (lf 958563)) (node (node (lf 84023517546408279781031942) (lf 9150666008041444212760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148048020) (lf 7010456377123196321800) (lf 12148048020) (lf 12148048020)) (lf 1117015867454570648) (lf 3260681)) (node (node (lf 121506572181645) (lf 8486484153190006341676) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 7969714100451206758426) (lf 12819292319) (lf 12819292319)) (lf 129757540286628) (lf 3293515))) (node (node (node (lf 1155211) (lf 981870490002604060) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 9150666024534118629430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724033677) (lf 16175177933)) (node (node (lf 1543675923) (lf 1117009265149542484) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 8486466160781729382484) (lf 7449485359) (lf 7449485359)) (lf 990909030104334484) (lf 958517)) (node (node (lf 1677910025) (lf 7822257242551085383708) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220161174) (lf 6272559594774731063308) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832853197) (lf 3195163)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8560054952304818077732) (lf 13624713411) (lf 13624713411)) (lf 131407277777063) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 116560312827956) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 7010528451209908797478) (lf 15235342531) (lf 15235342531)) (lf 131407143526567)) (node (node (lf 42334217707533) (lf 810742500255236140) (lf 42334217707533) (lf 42334217707533)) (node (lf 15503515811) (lf 136351925076026) (lf 15503515811) (lf 15503515811)) (lf 8707854107422429315212) (lf 1957999)) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 9150639019429028773972) (lf 7449468967) (lf 7449468967)) (lf 48934106488855) (lf 7986798679)) (node (node (lf 48930482233353) (lf 136349911810076) (lf 48930482233353) (lf 48930482233353)) (node (lf 450585) (lf 7453151215494289850380) (lf 450585) (lf 450585)) (lf 14832804045) (lf 3375389))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 725166411895472272) (lf 8486457135990288580660) (lf 725166411895472272) (lf 725166411895472272)) (lf 12027664488512300269574) (lf 1621361844068098150)) (node (node (lf 647185) (lf 1116991672963498036) (lf 647185) (lf 647185)) (node (lf 96768164659336) (lf 9150593969139103825978) (lf 96768164659336) (lf 96768164659336)) (lf 13893198023) (lf 16040943791)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 9150639029324633423974) (lf 132503030849709) (lf 132503030849709)) (lf 1777753) (lf 136905708339416)) (node (node (lf 972865490711117960) (lf 8855247897879028072492) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94905178115550791936065562) (lf 8560027917512914272268) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123709890961617) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (lf 99739700883462732043010058) (lf 109412288176133265261609034)) (node (node (lf 1302663) (lf 1080966174479351866) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 119861129461846) (lf 129205167038635) (lf 129205167038635)) (lf 1080987069898670224) (lf 132507192074449)) (node (node (lf 7822230220957885309074) (lf 136349643374616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 972870985852846122) (lf 12282388627) (lf 12282388627)) (lf 136904298930391) (lf 16510730430)) (node (node (lf 8043618172539877081226) (lf 128654404042796) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499741) (lf 6494019608349008805910) (lf 499741) (lf 499741)) (lf 1859747) (lf 3195205))) (node (node (node (lf 1188959098322862084) (lf 819738704125280280) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417381) (lf 8855392018564662329398) (lf 1417381) (lf 1417381)) (lf 44535388921869) (lf 7584194667)) (node (node (lf 10805715085) (lf 981896878281670732) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307602444) (lf 136355146301546) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12544308436063486623812) (lf 1007699)) (node (node (lf 118209782161559) (lf 7822194192156302082076) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691307031) (lf 7010555456314998652936) (lf 3691307031) (lf 3691307031)) (lf 12765696389844703002650) (lf 3211535)) (node (node (lf 990879889489035404) (lf 9150666019036560490540) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499761) (lf 6272631663363885400096) (lf 499761) (lf 499761)) (lf 61029942616135) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 7010555475006696325162) (lf 1613893) (lf 1613893)) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 954857688331354156) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005875298467) (lf 8855355991966666555450) (lf 127005875298467) (lf 127005875298467)) (lf 5436465223) (lf 13503521126143666798638)) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 9150566962934502342742) (lf 12819243183) (lf 12819243183)) (lf 103367511432038939215151126) (lf 16712130775)) (node (node (lf 84122774184073) (lf 9150548916650155622428) (lf 84122774184073) (lf 84122774184073)) (node (lf 991285) (lf 8559955859918876213260) (lf 991285) (lf 991285)) (lf 53332690034719) (lf 3522845))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 1008894837821472912) (lf 8855401024664405458996) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 98531217821735768159698950) (lf 1908967)) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 127555161325704) (lf 9150666026733141884986) (lf 127555161325704) (lf 127555161325704)) (lf 62128917192781) (lf 1974385)) (node (node (lf 86321931657349) (lf 100065759117336) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 720652914045222924) (lf 132503030833297) (lf 132503030833297)) (lf 66526963769431) (lf 16712007896)) (node (node (lf 85232590831888008332066826) (lf 7822239236948668891180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 7969759128750899150860) (lf 102816351084699) (lf 102816351084699)) (lf 123709823844560) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 117659958689846) (lf 12013887651) (lf 12013887651)) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 8633913991695816810634) (lf 136353804124246) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6107603027) (lf 132507057660081)) (node (node (lf 1237015) (lf 8486466127796380549144) (lf 1237015) (lf 1237015)) (node (lf 3557187621) (lf 118755510960216) (lf 3557187621) (lf 3557187621)) (lf 123709622493337) (lf 3227907)) (node (node (lf 15944730714125) (lf 7896125292435443646508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8560081966206000955414) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 3260743))) (node (node (node (lf 10268844169) (lf 1116976279532273688) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (lf 12249124496039062568972) (lf 7584194605)) (node (node (lf 11879456905) (lf 1080976070084001868) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 8855401037858544992332) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 119311307530437) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 98966515908636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 7674728314962298044424) (lf 100617327796375) (lf 100617327796375)) (lf 120960977617098) (lf 3326223)) (node (node (lf 4228128799) (lf 7896026217641687826484) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 7453277327278972731424) (lf 1597507) (lf 1597507)) (lf 56631493189671) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 7822338320538517733428) (lf 6509830169) (lf 6509830169)) (node (lf 14295802051) (lf 7305766430581369323562) (lf 14295802051) (lf 14295802051)) (lf 8781695141208057757862)) (node (node (lf 112711552966797) (lf 1035922481624170540) (lf 112711552966797) (lf 112711552966797)) (node (lf 15637733541) (lf 9150539925943575281722) (lf 15637733541) (lf 15637733541)) (lf 6375989323) (lf 16175194347)) (node (node (lf 46732801122323) (lf 6346382606463792283672) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 9150666042126304673878) (lf 16040452267) (lf 16040452267)) (lf 118211661586583) (lf 2023607)) (node (node (lf 119307280507017) (lf 9150638988642703196188) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638710399003) (lf 7674521151578461880332) (lf 34638710399003) (lf 34638710399003)) (lf 12913153249393488019486) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8855419039062914973748) (lf 2885984291) (lf 2885984291)) (lf 963883583311200390) (lf 16712081641)) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1187979) (lf 1187979)) (node (lf 58827831877675) (lf 136353133035596) (lf 58827831877675) (lf 58827831877675)) (lf 12396716473473078771728) (lf 62129722695761)) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959857203) (lf 936830094608564244) (lf 3959857203) (lf 3959857203)) (lf 53332287332377) (lf 1711434936395595836)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816283967642) (lf 8560081960708442816524) (lf 102816283967642) (lf 102816283967642)) (lf 1013430876934635680) (lf 3506491))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 1315075282931302404) (lf 128655075131446) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 8043708269824413548682) (lf 131407411765419)) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 131956025983066) (lf 26941055131685) (lf 26941055131685)) (lf 14295916739) (lf 1085498367919390896)) (node (node (lf 84023517438318590189256710) (lf 9150593950447406153752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148162724) (lf 7453115184498247565320) (lf 12148162724) (lf 12148162724)) (lf 1008925627905638552) (lf 3178761)) (node (node (lf 10478020867438799912972) (lf 8855392013067104190508) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325111) (lf 7674755344256643710998) (lf 12819325111) (lf 12819325111)) (lf 129757943185604) (lf 3195211))) (node (node (node (lf 221195) (lf 837755301926486044) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (lf 112713566560397) (lf 15906726093)) (node (node (lf 14027202705) (lf 1008922874092453972) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 8855491109851092566092) (lf 3288719403) (lf 3288719403)) (lf 121510330671253) (lf 135255098540210)) (node (node (lf 1253401) (lf 9150395794262824747036) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 5903624713299868942348) (lf 135801968320663) (lf 135801968320663)) (lf 120410617757850) (lf 3293463)) (node (node (lf 6375596059) (lf 8633895980591412068404) (lf 6375596059) (lf 6375596059)) (node (lf 5570617411) (lf 7969930276531855818784) (lf 5570617411) (lf 5570617411)) (lf 128108608643271) (lf 3490133)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 88521223381137) (lf 8633995059783214399540) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295801989) (lf 7305766433879904206896) (lf 14295801989) (lf 14295801989)) (lf 1908841)) (node (node (lf 7527046286980976582794) (lf 837768496066019380) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879620745) (lf 8265123232001670463546) (lf 11879620745) (lf 11879620745)) (lf 7449862223) (lf 16175194319)) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9150639022727563657306) (lf 1450033) (lf 1450033)) (lf 1108004270019068054) (lf 2039929)) (node (node (lf 720660063086346376) (lf 98967589650476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 6272613637970259607564) (lf 34638576050203) (lf 34638576050203)) (lf 53332690018337) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 8855473082258443518004) (lf 6644097059) (lf 6644097059)) (lf 8486466157489704943750) (lf 61030211084363)) (node (node (lf 1695889) (lf 981886982677020730) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 126458065109076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 117110136348821) (lf 123155503644696) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 972859991139221526) (lf 12148170915) (lf 12148170915)) (lf 12691900407449987498008) (lf 2015470)) (node (node (lf 6862900449933387776138) (lf 9150422824656682041388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124077) (lf 8781397857995132813332) (lf 4094124077) (lf 4094124077)) (lf 6913024035) (lf 3350935))) (node (node (node (lf 1630343) (lf 1105931) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 8855355989767643299894) (lf 11611185315) (lf 11611185315)) (lf 8634058124478159274122) (lf 1071986469458493610)) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (lf 14430134419) (lf 958515)) (node (node (lf 100615582834835) (lf 6641602571436743295004) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 7305604282303086018568) (lf 1499191) (lf 1499191)) (lf 1117015867454554264) (lf 3293449)) (node (node (lf 720662262378037388) (lf 9150566939844758159404) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 860289795624386718) (lf 6494019610548032061466) (lf 860289795624386718) (lf 860289795624386718)) (lf 129757942939812) (lf 3342667))) (node (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 10847144912192639614982) (lf 112162668904506) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 130306155323533) (lf 16175177901)) (node (node (lf 1812127763) (lf 1008923973604081750) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150548947436481200212) (lf 3154468903) (lf 3154468903)) (lf 990910679573102740) (lf 2023543)) (node (node (lf 48929945346057) (lf 8633913981795782049820) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107986125593821334) (lf 6493920523659648335884) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832853149) (lf 3244315)) (node (node (lf 10805829787) (lf 8633913994989921583156) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 7010555471708161441828) (lf 14161584323) (lf 14161584323)) (lf 135805324288199) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p26608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x314a620c0f118b5115e0418456814301f4050409d80fa0272619c05d18651166041845888bb020c22e429180ba0a42169c08105a50b2e04082ca859b020416642cf81020b3a386c08118810b4604082d08873017c21c416d80b605b20b9c05b02e505d602d8174813701f404d409f80fa027a0b8c05b02e105be02d816e838301fc0e041bf80fe06fa0e2c07f038910ee02f843a887b017c21e443780be10da318c70d0c6131ce2018c729a63010c6364c2980ba30a2697c03d01ca32e2696c31d19c534ae340873a99631714206418d8402016c0c68cb09a53173c0184d278cee1cea3d2c8390f4934962e186609a47016c100819302d933a60fa805506d233a2690c021005a10e268fc5ad098d10fe02f843e99db1a5c3a24ca181ea13123cdc0db19d91e0e3c1879a8f770d9c6574797860a07d41cf8ca107aa1e5c41f87ba8fbf1efc3ef477b90961dea68ec20101a1346e0af81128f431e841604c438102310a682c0551a091dae0768cb880e3016403840b58ed602d2038c54900e1346607b8d178946034268ac051193d344e35a84b29a2303ac0f34d0f8f921d5a686c77d0f950e761fa839c996732cc05a4d0b85fe3282684c0f71a0d1f5e42687d69a0f020418580d088b7020c22d4d0586c60a0a3b2c051016a1d94425875700ce00146524cc5865e03423e6c0b5198a055a3b4c0b50eca1da4425883f0eae1f340328007084d340e2a0842088bf020c22f4d0180ba0c340684cfd83ea01dc67e4cff86d232ba67ec0ff06d233723e2c7c5082133ee06d84950ea133e6246805107ea10a267bc051085133ce67980b499eb1fa42594ca9995202d2679c7690eb6019a3b7c76f016933c6028817902ad0e76321844c872f0e741cb8c448ea301443a84cef8eca02d2652cca504f933b60be8cae80c7014401b806299d705e406c82f9195d333e028803900c932fe2d084b6995f014465f880d0f3609ec0078005195d32fe028875f0eee333a659ccbf05011ef641687bc8e9b005405a8cb30e991e8e40687a28fa71efc3e94783901a1e0a3b3c7670169318e05a84b718c61d92674c0ff02a90af603c82bc8f63214c3d848458e6e2104429885090872114421476d8eda02d23f8c8530fe1339e098835899cb0a241bd484f909e1cda671c4a501a1026607280988f4302d465987a08f3f212c3cf4ce1847617c41414cdf907e1e5a3adc83f0eb5337602980b5198a05723d7c85d0f5d335607a85ad045d1eae3d087ab06451d8e42687628f531ea41914c458dd21cdc622883a90ab215439b4cc3909a1e8265fccc30f2d1e4e02a8cd48ea7099c177409980fa00f404c474b8f261e6c3a587530eae1f4465f4cdb8ed202d23a8c0b50eca1da43a587510eae1f3465fccbf00cd336641f87cc99af1e6c40687d099ab08ec13e4cd387ea14342174cd182fa327a0ccc03f03311dce02980db02fa02d43b287690e961d443ab8773199f018c00181548f5721343d54ccd8106332e25080d09993331405a4cc1998202d2663c83f0ee533163b98cc3907e1da2660c76b18ea05523d6c7530f5932fe00384288ee3212c3b84cbd80a600dc06c8179193f018c05a8c9f0ead1e064168780995732ac3c94cbb83e6055265cc05900e132de42587928efb21343be47c990961f2265ac0b50efa32ce4268766995332a43b641c380fe070a658c10102d91dd63ba882d0f3132be0aa8063195b1dc4655c84b0ead328e0408ca2995309ec653c7530f3532963cd80b50ea61db2651c315059d328611d827a8f5302d43d48c9f90961d9264ec63b0e5120de35e87558eaa20da64dc26b06ad071e03f81c69933150c395424b8496093437b4c9782ce0dfa0e9c1ab03a532560988c9386760d62648c7110e55323e12280308a971c3c2a5872a991b0cf41ac4c8b843e04cc0f04c8989a61514643c589026613ea402c33d02720d62400c57d0e751e2e3c587f3908a1fca3dbc70d0e511c9e40288150f6d1c2642e88008c6318c4393450f8e1214c40a9850e990b0c5416544c986260b32260c4c1017e1322641c5d70e7213e2640c019005a108263fc3b3076e020412183150599148e201852298fb020c253840308bd31ee191879310961ea2114c0bf019a08a263cc05f08721c6421b419980b203b40cc807098ef1f3c63ac82d0ee917fe21c85f70bfe1bda123c33d06ad032606280c90061091612282470ded31ce02f84a7086d31ae02c80f518d531c608384e498df1bac378851e8e5b1c3439644b5891a12d2636c0ed00b231ae0ce8070900f212c403423182020512115c231017608aa634c70b0e55319e065822c98cb03cc1994c6390961fa2291c083094e115a28ec5230dda14722d5c5ab0e75318613585de98ab020c1fe8c5498bf128c62ec05f07f610e262dc4a3098d316602c84a30871315e02c80f100e1315623884a108ad314e251843698a3137426f86f5189f0d5c626c27504c309840184c4b8d0a31262c5873a988f1cdc4008c4590ba213a621c317059d310612482ca8c971ccc33484450c9530fe1708c3d8e6e1e9441c885698771a1461cc5830e7530de37a86ed051a0dfa61ac733088a15a2619c60f185130c6083811103c130be26b84d9006130b633783210d8530ae39a833907a20eec1d14c2984920c4c148446d8cda11b2613ca4f0a5e294a392c6f90e49) (q (ReplayFast.packedGroup 6 0x2e226e3c48f1b8e10b25dfc2f905fa2efa3d5c6430f55392602581489c8f183c1484e45861e0f7a721c81310a13906040831501a1148e63e85230cee197271fc57f03c903f607e80ff16e91f3602987cc9c7b013c01842bf85ee08dc16b82be9c7712742f384289c73081408481749c47129c7114cc983da33240ad4e37840e0eb418a83de9c6b0eb462d4e3385d603a404e4e318b16025c0f34e2f8b0a38824bec3c712f938b6266852909d138ae2c0873a9c53136c2b8414d820606fa0a3c14d0032051a713c27106ad389626a84f89c47100c21c4e218d061cea70fc67b0db5387641d87550d85386e02484771c330ff42104e178de6177270ac7f710a11c3e387872a9c2715ec26a84fa9c230cf41db4e0f8fe2139a706c4d509f9382e138835a9c130cf41ad4e0784e20d72702c1671c071c742924e018e3a0df26ffc26b06b937f641d88250c9137ee37885d90bae013c1ff84209bf3134c27d4df786760d6a6fac4190bb937ce38e816706f91ece3f987b29be3170c32d4def8afa11442b74ded8f1a21426f5c5c7006137a63f984e88fd71f1c3f54de784e2091a6f2c2631b1136a62e38da89bc720844274de189aa15ba6efc5790e75349e2c18d269bbb160c6ed4cc5864e3312111c6a101a1086e111821b01a1376e33d873a9bb30c7435646378c6e1ca23c3c7af0f0d211642287249baf0cf41d84dd584860b326e9c13f06b9208e421882283ab0f1c10a81d49ba3133c2b4481780aa1f4466c8ca719b6002c13e45f58bea205c3744dcf8092026a6e6c39f07a9372e1fa8dc98852371e68780669b8b014c286883918ee05726e1c0391b83036c0334dbf807210a46decd0f00c936ee01e809a9b730c443658db7894a1ab26dac1091a4536ce26d856e9b63081408481be9b5f1a142434dad86ca05526d5c3330d920aaa6d4c5c50061369e0fc836902a9369626d85790add076608181ff03b206fa6d1c7230c4d349633a8d249b4306fc0e181110add1eae16b82370f55174e2e986f6995301dc02a830503ea32a26cfc50502b934a62e88d288c17181430586f69b3b19b435e4d9b8b121cea6ccc7170e7d101e20384050ded365e3e984268f4301e4180839f0f4133a61b48ce90eea09ea6cac03700d1364e67b84209b23128c21c4d8f8d3e1cfa6c6c23500c632ac13d4d8b895610e26c4c33b06ad34ae2c58d2a9a870bfc6a14d8780b608240684d858eae32dc6ba4d838e2a1d0a6c0c7610fde12da6bfc6770cc135f6352873e9af70d9c0aa4d7986ce32ea6bbc5c30bad197e34b865e9aeb0d8c65d4d1d80b63472367c6cf0e7535ce2b081b083bb077439d4d718b0e1cea6b7c7590f22095a624c67d189135b60a2814d020a0d5a6b5c0ef197135a61f884269acf20546b2c75700d5358e08081749a5b082402d8d2c9ac3178421c4d5f803232e26a6cd4d074535761fd84369ab70dd41b686f69ab30be42f486b30d19355e3ba82809aab1ad43474d5386ce32626a8c3370745353e25184c29a9b1ebc4274d4b902a1dbc3ab87d300ce001c2134c7b85f217a43598c7b04f93526286815c99eb205467a4261825209826a3c35f07bd34f669e83de9a8b0fec21f4d43847632dc3cf827b05820d7c68c4d418956317269fc5850e7534f618e873e9a770c7469cc4ab01a11eae17b87ab057d34de1b38d3599761dd464c4d338ee2326268cc39507bd342e075847d013933f6020876a99f71d6c0334cf788020ffc37b4cf180ca32b464c4cef87be0c74675c7150e7d338607a84c299a7010465c4cbf82f2326265ec17700d50e0606d806a86f30de4377838099670a04652ccd70851217602a8ca490b7015465945ff80be17fa42cc03f1971215e03d8cfa8e97015c3a5485383da32f23cbc0550f2d21362488cbe873b01ec1ce484b893e166241fc30519f920f602b8ce09073125c669483180be3462417c1ed19e120b60f68cea8c9b123c67b406780a2019a034c05100d10196028806480d7014403546498e621932323c7310c911596398864688971ccc2b2427b80aa09ea15fc079057d06be03b81ae836301dc0d8442b80ae10aa214c0570851112603d8448884f015c213442f80ae10ba216c057085909fe02a827e85070154141427d80aa09f2140c05505010576029815c82af014c0ab415980a605620adc05302b505560298154888f01ec223408d80f6112a03ac075011911b6257846c89db1bec27644eb8df613aa274c6fb09d10b0603c82c0889b01ec22643a38e6a0e8a2b4c7330ad1159e3998566874f1cd41d343a58e6a0e92273c6fb09cd209e429883c8fc7214c3f1478990a61e2200ac83f0029206e41f881a902b212c677474990961d223eac84b104d1f0e42587d48f731f0c3dc47a78f861e9a3c7c7c30f1d204e40a88128ff720543fd47f7902a1fda3f3c8150fcd1e3640a878c904b20e441248179072205a3f2c8390fc91d3e42e874e9043217441047bf8f7e20c240fc7bf103d203e3df880e8fff1efc3ff47ef8f7e1fba406c80d105d2076406881c901720b440547fd905a1ff23e3c84d0f8d1e4642687908e6f216c39b485190b21cda41ec8510e6d20ee42b87368dd320f4374474f90761ba200ac74f00291d263a48014997701546854c9981fe014c65d4c8b8b12322a642c70f1931132604084c898b702046424c5380be) (ReplayFast.packedGroup 6 0x27fe39a873113fd25b61e383bb12d93dee29a8a149dfb27a41c48a149ddb0374776426184d209823d0c1f50f412ffe06e8efc97472ffc5d14e6180aa398272ec4911cb9371e06e8dc69a9b15146a64dc583f637126e6c3011b9933a61828ce88f370be43cd41d38782074a7a0c6791e813b7e0fb8ede9b3f07ec6cf4e69893a39a2729c0f71ca539661878e589b5b07e46d6484d81c221321cec4950739212e0fe884a907b0c0c41e483980ae20e27b9c57b1ee53d3e2468f4e8913162c244418d8e2a0632759c6671d65391e18d8e469be319d46f848998ce222625cbc735172d1c36189870c845306541144f798be21d2a7bbc1b90ae21bd41db4f758dde0ec27b9c1b91ead3dc61a1837a8c5b18b47884f6f879e3b823b4c769000200346de4865871e21927b6c6f30c313dae2e186750bb13da606d874a9ebf0fc401c83671ebe1d5c3e48cb7085202cc1404f67850232ac0324f6586ce22aa7b1ccad00c93d8637a837e9ac705cc6b181a69b9312a418b86570d591d2e6e4874a9ebf05f40344f5d846a09ea76bc23b1dad2f7638a84db0a3525f6025814a839f0eec4be41cb8396073c5ee4f5b8b0213ea4a0c9470c42250263fc3b705d231fa493c38f0726249a7acc235060a09ea6ddc0e51b753d5e26a85709eab1bdc67b8f538b9a00c27a8c3fb18a53d3e1f98463088d3d362fd8d8a899309242644f4b860a0d8c42d4f49830a03640324411807610427a3cd9907bd3d1633b85cf089e196a7a1c24105213d0616382ee98c70bec07186b918c53cfe03b80ff03e61d3279ec52d0a6214cc5814f3b808632e2777c5f11ddd3ce62c581e69e6f161c27e4f35899e139a799c841099e383a798c2351df1390e72185a48b4f169c39d4e37857a1e8c7364b9d86be38da272c4e50ded072e0e881cb17393cbe0fd8f2d8a1a055a242c57d09093cae37884fc905b0da44164f29856e30aa793c0db05f220543e6875700060192792c23b10b91e4e17f87929a9b1c746a64f23802210ba77ac67f0e752dc666f827c96b32dc42348b58847f06e477a423d847e08f43a74f218b82176278fc6f10dd6148230dc30519fd185e30d86eb0c2d3c762c38df89e3700342174f198ee2055278bc4510cb533261b483051991122634280970911399e0f98e669e2b19f433984589b93004c0028dc89e2719ec2eb4d718cfa35c2788c70b0e513c3e26684e69b7f0fc46df4f0d85061dd40ae4f0b8e221ca2784c57f0e753c1e34182711e0b385c1ab4f0380ba016c19d837e9e031c2c64e4eff8b82186212cc2350f961f443c88ca7103a096413f83850c493bf63ae87cf084e001c0324efb8cae19643094ef985f221723ddc17d0f751d2e3a5827c9def0b4c77ac34307653bce2bf81e69de308d4777c30704f93bb62588cfb99f61fb2775c0c90871198e2e486629dd324741c789189dcf033405f8195045d3b9623b8ee387fa115a770c7170e813b7e2b181b087ab07f418483d49dbb07cc07f815c9db7014c0fd876c9db3102c37b4ed785fe0a0a76ac10d0a2e05d2769c1f902b93abe20f804b0bb915062548653081611620c6cceb1b06150474e85b11d5e16bc0c6836d09a6146c27c8c5f0c0a1bda768c21b1d7d3b3e1c78a2e900720944014ecd80b605bc01280d09d971a6c764c7130e7d3b1e38087249d8b134c761c71d0ded3b060b3871d1d793afe2c285b29d7b136c2b78e230a493aee1018e409d731ce40f181e1008a027270cc5d90bae013c70c4eb78e3a146a75ac341025a0d6a759c6890b761592758c1d70f1613aa603c04901412f5603e80810d063a0a5e4c5510e552e5e398865f11892e4e6038367179118de38586368e1f1c3c5cb846317251c3e233846917a9155e2ab872a8a8f151c38744b98b0612e2757c4d31d5b1c5428f490981060204484465f8ce6197a484cd2512113aae2c584849d1719c47454ea9827237fa753c08301023492752c6f306ad3a8e08a8dfe9d4315e474d44b98cfa12e244cc083010219a469288989d3f099c1764e9d8b0215046fc4c0589321a44406876c97732ee416e8c0497ff0b7416b8bb297472e8c16d8bfe8973020c03e84b909093a6e041807f0ae53a2e04180810cd63a2a74cc5371d2f133c2744c09810601fc2bd8e9497970adc2228c1917960da46044e9589aa15d2749c83b0eaa1aea3dac8250f693a4641b883a9d1f0f444564dcb892a372a746c5c10ded378e6f1864684a31cd41df82508d7f20ec3aa86be9d1734944764e89810601fc740465f8106020432f4e879d0e244433788989d0f199c335889a9d0b1cd41284e8384c60bc2740c4db0aed39fe060802502ea030c1ef8d829cfb19b44284e7b8c3e09ac1554e79871222ba480c0c101860f7a47ac8f50a6a240273bc8b7114f0e0c4534de99bd2215273ace1509cd073e0e78ba09ce732b40aa4e71809202726a6c16709a6147a128c66b056e3532127c24f04a21bda737c6f704a20eda736c07905ee1db2735c49907ea17c42174e698be210b2733c0ff0f99399622c845f0afa38a2731c07b092e2052730c30503fa336a72fc13506b939762ce85969cb7081c1d681be9cb303cc72bc20301a13956255843c9ca71b4425184c49ca30c2c1748243059539161018e449c9f119c2318b829b7b36f4213417f971605fc5b94e4d89561cfa725c0f501ce))) (q (q (ReplayFast.packedGroup 6 0x362c36c4a53949a294c29a8a5aa133313484a9098a1431c6c61186f6a13f0fec84a509d86fe426e08686f6a13304a41ac4f978e3a3e5a752cea50bb11a6633086990595425e0948030a12b0cfc1a08030a0f7105c84a4c23868a308a685c0491a15410e26d907a98470d1c0184c1da08624e429d8abc97cb3074611839f17c93c9e02a8f26a12b04fc849503da07a2b12849ceb506b60cfc01841db83b604240cf50918e3a137c1a386f6825716246178031025613ea847c38f1ef53aae04b8eaaa11b059c1bc508b82620d72844c6f506f5421e2af8e050aa9421650f8f7aa10730ac54b50658cda3f7a7bfcf7f20c91da602b8768a0d741ac53450818afe06cc2ba507f82d6380a544c66d1511041608281070ded41f605f80cd045d086610f82189b5f162c6d7507b8afe15ba83cc10b0a411e8611d87a0a0ef138c2b850758cda211276cc2c71db234ac83a501da03a2aca83ac5c30cf20b1c32e86610952115c1fe8fb4a0e70b1c7f74fcd89c211624cfc38f133d14b656289470a5a2b3a560cfcd15812b1e55d852b158d41c638c8614924b1c7c1c98924a0df08842db4b0d899e133458649f787120e3c4fb506d8712299a395c2210b61154e2a9872a986b162427d4803900630d27a9c7190dee172c7a949fb882613f2499c93313f5325e1e289de94ef1c7464b44dd89ba172c7fe4a3d94ee28f24f8c38f13e129ce5398a389c6f0bdc71b506b87120e1c4a64e6f9cde401a2abc70b0aad41a640185649a73017c69c4e958b1206e474a5067880e10fa832cab90a6224e2831cac90a5a24fa830c0cd09851f163e2905f867a326a82ec4dd1f891afe19083c50d7d416e207905984d6176a82bc4dd0ded3a46250845a988f0c847484567988e159a82ac4af158507860f0804903c9143e268858d0a1d414e2228eb29faf0c8435e47c59e023f5a3a4c7490f8941462e085da9fab19ec7ea504f8cf6177a7ebcfd7142a3f5c7aa838913d13f5e7aa8a1f871e0e0c52d49a59fae287c4d24567899e159a0f0c1e103ca039c04e504d803600bc210504b8dc639d2824c63904da177a823c4150bb941161e183c5135140f681e8946a08714d429c893ea08319bc4224a658e0a1c04532503f8b8e09742ee503d8a6e2b7a7bdca0d1ef6281a818c927142a0e344a34925926624927cdc4cd1ce93e0681e8f811f362b1279ed03d1f0240c44a68f3d15fd40f655e8adf0a562b22738c4370c2d322e2c48133191639c40f2503b8a5e282281cc5bb0d12191a81bc7330e6228d24fdc92d070e27ea81ac3c5133d402e27c900b09f940ce2ae84f8943f19c450f43b587660ed40408348a06314ec297893aa05f134c7e2502d80de067a1a4c349069600c2815c07f00fa0792814c22f03c53eee63e845b1f761492499c38f07060e34499502783c20794073822ea04b1ccc3988b1ea047128422f502187fa116280fc3490b8e1bda4e9c61f0f6d27464e886690cd6199c4e9501d895e2b5a57bcaf70cd6199c4f3501ba03619a433589d4a03727943388af8936719ac33389b2a0331c6c14685c10c5e185280bc38f14ed405614790138c321854396c4ab086d18d631a872ca0230d0c1eb83b2a01f0ac47f7c34307ae0ec27efc7331fdd3d561a183d70e2e3f7a57bcb290cde27924f1c03106923d524e8c9d115ee19c44f149d18cda19bc4e8500d8e022112805c1330ab93f7e7ef83b0a0131c6c2e686f6a00f0edc1d983150599309e1c48c26a00b149c422c6f91089400e31c85dea003171c12e85d88c5719ec2e0862b0bad3ffe2bd8dda9ffb1c6437b4ffb8e363d527fcc57b09aa013c02584fc9fef0d0c1dc4ff5865a0bca587c4cf099a2c3a7f9c61f1e213fc61e383c512bd3fbe2678e749f8f0a347e3435186a23112568c53515a13fb62868b8c9fd720743e843d983760f642b88fe98dda1d0a6f5c5df0bb210746f54fe7895a390a7f2c6390db53f8e38d837e9ceb1bec73a4fe186620ca40684fdf89923dc27eec6870ac93f6e02380a09eef1bbc3944ed98afe3dda204c4091db13f6631c86d29faf19ac33489a09f8f1c6c7b847e7811621443f3846e9f673ecc7e38a2a9f670e3c7d94a77870629da3a9c32d0ea53ade7018eb702ce157a7eac5c10c5617627e9c4e3037a15c27e8c3d71f9f1c5c3a14dfd8cd237f27e6c52b1595385670a84ec9f970ea437b4fc98806129c22c4fc7870629a2539c38314e53dd67ba87429f8b1c5437b4fc3894216ba7e0c1271a35246e10a891a92e70f0c4b94fbf87860eec4fe4fbd83b216c2393c38914ad0e9e39383a69f7703340b64fb9805a00740a44fb789ba00c27dac2670bb93ece1c489ec93e30e244f84219843203427d8c3d71dc13dbe3438f6e92e30f1c4b84faf8a92146a7d6c6211d8d2b7629a8adc9f4b17047d24fab86fa3ea6102810903813e9e1c489f29f4b18bc3094fa3878e25da7d0cded03ad3e7e70a84ea9bfb16ec6fe4f9d860a1eea7bfc5371efd3e6e2978ab89f3300c41a58f9789be1bda7cac4df02d2380a7c9c6ef07653e460718cf49ac7358c0d24f8f878e25d27c6c41d04e709cc2ee4f8b9332047c5844f898df21bec5154f8783fe03426fec7311bf93e1610a8e4292e70f1c4b94f8384920c4c1694f818a6a14a45674f7f8a5224ea4fcc9f90712290a7bec8251d65249649683891249) (ReplayFast.packedGroup 6 0x9c1488ea70102187c14f80891eee384445b8913113a232473f8901056e0f445c94089818602dc30f83330cf6176437587291ced007e00f80c30182187c1ef8e1100eb3c4473b401f9d4e020c03e8073010201fc00f8ff310c222dc48988a71cfe232447583d116ba2d8c5a98b6b16ce2d6c15c82b70576035c24a83f503e603fc03a80b50e9a11143c08089035d229e45388b6920722dc0618027121e0a4448188c9114f3844453490391d60f442f68b6091d7020403f8b6516d22d7a00fc61f1e22007a1dac07d01022e8a00fcea7122622dc061801f0052005c040802700fe230c44e88eb05220a547ea8915076a0c8446483d1056e303a475c8b70c3e0aa413588a6918701f40408e9e91631bbc7b648978186009c14880830102240c46188b111d624345e58896876f0d0c1db4e11810201fc7084d0d9072343476f51819136244415b88c6a2bb1c4c2e4915c96d30e7c5b44deb8d0237aa8bfc6810bad45f6131908a9e57161c20c8f2b1be909ce341841f04e53d061638f4122f70bc4074809aa2f3098c177461d8c3a31cc32d51778532067a8bac23504fd45ce1c78a06a2e31d5c032447d88fa373a8b7c291054d45b61118ceaa2d7262c08e8976a2d305b40158290a2cf1a8436a516586560bca8b1c5771b6214927e3c3d71f8d0b861df82e0a2c3093c166515f8d0e3a4a8aec6a30c25456e02280a0a2b3099c34185d8a2af161c20c84f8a197432c0184fd98cf63f628aac7130d4618528a9c73903c53f0626a8343037a3f020e0c4d30e3a059c29040e58af216140e0403d807a03928a8c1670345438634190e08d2b172434a514f8d9237228a6c58909f9452e1b18305050142263769088996717b41828cb29ef312747bc5149862e0b4a612c4a30879303631c8f6a98170a341544bbd8b5e03d42d84bbb9776302c2f38c0c977717b42f48c24839b2e2c5dd81cd1779451e12782caa28b081c1d68da0a2871cec23d86cf01ee131285ec0bb019a1312810c4a120410e9619c83a49233337c77841d1821242f20c1c3530306074448c4149807e05228a0c17302e202ec6af513f894e100c21f513d8676012c1ac513b8bd23bc43ce881f0c4509662f68259085144e640b8429226f0034009885ca20b19d488251118b82444289ac49f0d2544ce69782a6a26315e42b8512f820205c2896c20902e53f0e7e1856e93d70e241c789eaa25715ec714512982ce0692893c13906b9168e2c685a2a24b18646118a76a24712342594f7784d63ddc1ab512184d619ec752511fa12a00c40928358a23b0cf437b46198b9610cc30c511b8cf609ac8008c610bb20d6c200804d024a00c288cc2551b11445e3788570a22b1bd4377851ea2271bbc1ab51118c5e1762887c4550add3da661482a89997013c5d74a7985f23da23b3ca79070629023b1c1ff00fe03d4665444783fe06fa03ac3f5092a015c03d81f30ede1d9c3ef8cc30ec6111c15e81ab00e9344e0718d1299e70144679510d88c61042885c08106260342884c49507ea109a883c1f302ad35260fd8d4888eb03ac25084750136007422b51058b861972881c6970da9440634b873ea1ff1a5c32e4f578af63d5a652c49d046a329287ec6750e7543ee3778c9aa1f31bcc375837ea1ef0cec64d50f58c763c2a879c50d1b79412618b824f1ded3e8e1e18fa297ff123c5ff4dcd83ea37323cdc3670f351a5633986949b5f025c6d74ff18cf641227c6c3c31fe138963428f8c9beb1a046fa4dab8af238a20dbc57f036d097e341825e8e2315ec712418d8b0206322a9c7110aa5332602a8cc8980b01ec6024cc180a63302241c3111b5512062418739090143c61b18f58994b17c46528eeea1df1e643ae8065000a09f26dec17917fe31d44178011000636f2876c0771ccd43ae0208c8ea1d31cd4873c6fb07763852872c5790b65438e0268c81028943861338f20a1bf09c417950dd8e261aac3a050db809a10825fbc46317ed436607a8ce2a1af19ec31c85d89eb7153c7ad42238d3e088a83ac62120e94356267811b09d21e2c0e94af9a1aa2ca43368af8a1ab199c3348afaa1a7012402681de976b01fc03e8bb4a1a301f40418486a19f05a428f50cd8e360a340b4837ea197308c7cb50c982be0dfa863c6ed0dde044a862c67b083a4122072c0e50139405e2e284170bad3e9e80b8fa6a187177c2ec85c5084124ce4928932a18319ec20f90488a77234429d886ca16f1bcc375837ca1330a14129507b8efa1d6283bc60d0ded41c626784eaa0af01bc1565029883e41ea12fc5c704be1762609c1ff038d300601881b507692fee1a18a7694631c7482b4a25944a3cd4518432785e20bcc19382d284eb09d484c42e1856e0b824cec3bb13392fe620b84d709f91a5634a865c876f01fc04083b697472e8c6078bab05be2fe25dac0b7018240a25d7c083216d2e965d28c13176a0b746004ba5974a0b5c16f8bae974b2e9416d8bfa836f06dc83b4ec389b63b0a738d0711ce142fe18583110cb9418605d9060a17b08140b750bb840a04240b650b9840e071a85bc3fd006135461de8d50a16b0c5416950b380b608240868fb702e942c637a8358a15f0dfc1bd820902dd3e2637e8f88a15b143473350ab8a4e14747c046998b8619ec6f8866104861a62854c33b1d85429e15b82e4a14b0da43cb50a39b22)) (q (ReplayFast.packedGroup 6 0xaee0b38554829701340a542b988c6448a10ec3c71f09075e10e85b4839b08742d84075821e06fa039c3c5078e259201ac21503a5007e03982b90cf63a9c01a8733003e1be406280b70c3e073444688d9078a213c410807503ae234446b85bb057623343db88cb098611147ee8fd885771ccc26785351cea0e3c2078c61114501d601a80730e66007c37c884f10423a9c46c80c3010600a40128017004e187c25c88cb088a01d477588d70b7637f42b282b70d0e22e45dd83b7052101d62e0869b0e2601d430941cd80e60ae475381cc83af170434d87130576184a0e6c88d0cd6236206bc4d31ff9035609f80d480e700d4369801f1d4e07340eb846100e61f14430888301ae1ca445240d78df2325444d4073839a01cc75387c480e7007c01a81cd03ae0f4c171807301ae3a9c74387330df2213c41080c3016e0ccc17282b712090b9601a84450106020432586b31821035e1c7889e80e7230c30f86d3006a07340eb8461003e18841e982e51d4e3a1c39986f905c6213c384844501ae05dc06180b7066621e487b8dd1120239fc0d5807310e50b96753856100fa01fc0988c9503ca240473f8739114e225a171c1cd1d4e1f1417183bb11850b8e3a6889f077e221a0ebc3d311b600d400f81cd111a18847538e870e661be430f8321078a2314427883b11861ebc3d282b705c230ac12a81d721ee22b20ebc6811e42235a0e6c01f0c3e236c31090e111ad035e00f89030f6e00d436981770186030405b808300fe38445ea813921ee0ccc1ef8e7f07a6230c06a807313822224439844507a206ac5f140d58b1240aa039c08301020adc03988ef116a11141e88c18806b23fc4628bd50069021e098902a806b23147088087172e11e4369801f0df2030405b86d505ca073406b831f05c6223c4e0888b10e6075c413822d112a1f0429a82151f0a0fb401a846701a90b8e00f86d3118a11e404386d505ca073406b831f1c222e5c00f86f9109e20ec3d787a51d4e110c2d2808b05c51696708887711020e24170911910e9110e70888ed117621a41708c2b04aa362445642e39c22007c5cb8ea70df220ec3d282e704aa0b8c7088d89071222cc15b88a885cb04c464a88f71cf1035e22181d701ae3a8443e41d79d42224a06bc44308f21b547538ea1003e1be404388c51c222e5c428878d10761e9442787af08f222fc473808b0b4a075c08a80d718560b9445782551bed16964628e1100fa020475380d707d62ea2221c8c5003e1b4c03e80810c3e110c12a85a510fa21ec4398389174a21d443f8df68b4b11e44628e11018202dc116807d010222342d288e91212230404582b717520fac5cf45a5918a11e40438e110daa007c30f82150b4921fe0cd82ae8b4b2e5c45e4443918a11e40438e11172e1b5400f86f9104e204430f8443111e21cc44a8535042a231c2d24443918a11e40438e11172e1b5400f86f910761e9430f844310fe085445ec8bd118f12b470f48bd8df2020c03f8e4311e63a0447a487f918a384423c80870daa2e5c00f86f910761e9406080b7045a3a9c040887711020adc17083eb04d62f9a221c8e91212230443f808b214d021e23c88c51c221b4c0bb801f0df2030c06080b71d4e2f5419990f707be39fc44d83d311862234039c2b7010601f4039808100fe0c840438e8f181d0f4e75388d8810f0adc6088bdf178e2ea4607844303e603fc04383d307a2330244dc8c7116a244444d83bb06720f447424879816e030c199807d010223ec4728879117a223c47c808b06420adc5d441cd9c22073443b83bf10e511e623c88ce920b007c1c7888692070e3c45148ff9812233a47bc07d00fe38fa479c8f30a5614d447f48f391e614bc47b447980fe020c23c487b981221e403f852b0a6a21ec6d5887e91d7133429584e8918b1ca445148c39c2222e2453c26b1e41218644d918110c223ba3dbc6810f6d226615b886090db01f40408e8290d322ec15b88ec90c3020c03e808100fe022c5d68b9b088a06ac46241cd9c220f341e08bd51115072e0e581cc8f6f161c20c90d08e9b0ef41e4888a8e530e3c00f46d59d1622644e046d3803e0e4c43646cf9bda074a331c39310d118ae70888c912161ccc43880c1016e01f403f822f176a0eec0ef85890b16045447e88f10df63a643fb885117aa226223cc57d0ae5007e00f88e288971114334906908950aee05b862b0cf61b4c36a8d4f08f21b3a00fc01f0052009400b802713a63baa159c5811bb501d606280290d3633ac21b401f80ea43dc00f40d58106020403f8beb073e2f6a01ac07d010201fc5cc839f173d007e0618075006a009c148801f00c239ea01ac61f0f6e178403a8e11003e01f4040861f119243dc45b82b3056a389c44e890107a2035448982b7006a2eaa06ac0830102198a01ac03501aa020c0408c191b96305a15ac6ef0de6184a159c01f00ea43dc7088bd51cfe22dc4648051018602dc041807d010201fc44e890107a21a6c48a833306422f846078c1f176630845e682b5056612541fa80d5006a3cfa15cc32d1185022614682ac80eb022403a40d7917e0adc482401f803e022630f8f0b11c5007e30f801f011217048ac80c3016e0ccc7ea826b0f6e39da044c01f0c3e022406b890112063ddc03a40d79c2201d630f8074811301f404080890d06099c17840898186) (ReplayFast.packedGroup 6 0x2dcc71c8b7485b32dfc071803700ce1d843f787570f92122c16c85e10f4a2e442548b8d170e01ec88485010a1a140c5b98b8b032a45a40e8837116ea2e040fa82e485b3122c0718cf9170e12a45c886b505b212da44fc0371b95226e0ba8b728e13126c5c643f983f62e320acc6871136227c5b982a516fe0fe40bb87c705fa12742f8836705021e643ce8c750fa63c8c0ac43f981da3cec5c183f10e12315c1fc8b888e1303b479d8b83113601045bc87090f8d228e31e82bf16f91c2638485f10fa2329c778489f9722226c07681931e762e0c44f8b890546315c5bc8019054a0a746918b7f16f62efc1af870919ae3d7244fc869172203b40c98f3b17060fc41fc489b81da14047f68b730326226c79d83f11705226e100819302de006462b8b8907f221a61528b7e8fd70fd424a9109085216445c885f10f8f0a745bd45918a0216447f68b73040203b40c9816f03a205cc766801916ea0d7c188831d062e0c6c62b8b7f17022df45bd8b8901c608ec65445918a0203345c685030a1a2e2c5b9819d02de0064636403b87e2123c00f842504b22dfc07186b910d217b45bd831b0076109c2c884a9170e0ae43f5910c8b2303b468e84119fda2dca01dc03b07e21f2c3e3910d08222e1c23087d30ec21f4440e889716a2109412c84a916fe1ae42c88622912f037403345918bce2e442f68b7b063601743e9876119b2007c247805701c6370c2c88b5101da03440f4820319b61ffe17d8b8084b306045c58d3117060fc4247829f16f200ec12c853f85322dea212c181171634c45c183f117221ac44304181803e03b402c848f00ae228c00683f5170e229444b84a9113e17b42128b7b063634740688b7303d2080c5c68b810b3a318c5bf889b0ef21c8c0c087ff0a7d227e247889e914b123c5c885e7114a227e44f842c914b1ac42f387d1103a368a451c48f112e109c44fc5031719226e0768059062239640688d1d171a2e040ff8b7301fa0d946a4489799b21fb43e88ca70f9e202c2478b8d0a06167444a8b7f053e2de414c8b7b0bda08d413e80af1cb9225607186b9096d224e2ce8b8c8e532e2c6988b8287f31ca41fc45918bc201dc5ba807b170e01e45be87c10bda2e445bd84a90cae372422d84c90ada3bd2191c2d706450b6624e864d085a0b642c88b8c90c3179c4308e3a911f0fd41ce87d919b238ea446c16306f9222e14f8b78910f0a9430b488380f23c92404c2a3171e1acc183849d0be220242f8849d19b2337c214888180263bba43fc7c1171e21ec43ec2a316a121ee07183071ef121e65c182ad88e24082051c0a30bd21e4c3ce87bf0d1618f43218b87055a31f243bc6b30bd208cc005823b16fa0c5416983ad16ea2e3424f81f709851a2e35985e905f21a2a43ac39300d5130e17c805510ba1db43d482330476203416a8b7d0d1a38d462d863d0752401a156c1e901620ab425684c31c962ddc439c1f11719130e20184a700be1acc2f48687003e0be47208b7d04761e4c63d87990f3a32dc16b8c750f7e1d5c5bc868d0c7a3f242388b831b862d446298cd3098631e428084db02ee2dcc875836701f60562156c6b30bd202c40f482f917121f045c2805f094e100c3f28b81055a39045be87930f3a1fbc3df8d130d1a118431e84588fcb07f45c642ad863e09dc5c681f116ee03b430f82ac8fc301ec24687648f371e6c5b9474d863a19261f08b8088df2dcc0bf8cfe87f31d345a842d9801a0bf435a80e3091e015c3b78cf50f7e1a3c1fa83f107f2004c071848f00ae2cac596866908de1f843f288211076192416c83bb1c6d21a621488618f1a1f42414c80d0d211f0635a82fd0bce123c3e0880990521a423e0c6b50bce206c31147a596fe1ad4071874d171e1e943d7c7d10ebe38ec00380668f4b179c3c6c81d0c451d3617e80e31ef22dec35a848f052e2de401b80670eae1d7c3ea87ad06460b5416b8b7d099218f43474729853a0a8c5bd8ca516f118c61f58b7e8bff0fac5bb45238612124c21b84390a0214542f08b8d171607f43488e5d101620aa261cb9101e2314c2518c590a0214542f08b8d1716127c2918b81061207f4348882b1016165c2cd859f098e130c5bb86311e3a064c32545239722314c5c6849f0a2a2e2c62c85e10a2e140425180f100b608247208b7d0606148c2b087290c0617fc5bd836d021608ec6918b7703e2167c2c98b7110111ca65c8820901e2128c02d8e4116fa0c0c6298b8d093e31642f0851718f22e3c00f80d106322dec738823b0b9209f43ce87bf0d1a190c5c38e65021243ac2fbd13b16f1148e5c8820901e2128c02d8e4116fa0c0c5c6849f18b217842918b8f003e034418c830f16f639c45bf823b0b92117c13e8b870f3a190c3df8d588a472e4410480f10946016c7208b7d06062e3424f8c590bc2180c15185f716f62de42918b870c861a3448c88288e1317c41f8849d085d1b5624980dd0d6a360403546d386e230a48ae8f82811f023c0f3469b86621b6c07882ae87db1cc41f6464b983a40f22d2c3571926012c0a243d387a60e341c98a2288f319fc196917888d33d0c15744438a321bda08ec44308d2259c08e895e88d3046408d89a28887248448b811f123d0fb6399873515450f4e4a5838f12510efe1df8bc108d22e221dfc46b08c62e1a172c2fb19e50b8e06e8cfb0571)))) (q (q (ReplayFast.packedGroup 6 0x2dfc2c8c7230c4e206465b87d5229609f44148b8110ee18f4345453f972212d40ac8b8f16f617dc0ce8cfc896b2e0c0ac8b8f16f617a435786b10d662e245bf829f16f23bc43ce87d3103e10945c585ad171a310424f8b8507e214fa212c7230c490af60ac8b8f003e03b402c88d10e9a03420acc425170a056415e44258f8e12d415ec591170105660ac8b9100762dec15182a516f22dfc15e84a505ca2e22020cf5d16f100ee0208319040603b402c829505320a745bc8b7f171e007c31480d1170a10942528b89007606043944425972210942f386b3171231ac2508b8d17162e1c391850322123fac31340418632080c02c80170082010c5bc8b8305320a745bf8b8f0c522e141f8803b171243645c886b310c118a602c80ed0406007c18c80d109462e242558b910d62129c5c38b8d0916187c14c8b7f0db2038c3148b8b1a6212047278ab48c531c8c2ce84b70fda206c31449299aae056a25ac4b505792486187820301de016414f82a516f22e3c11a801f122e09fc72c88310f3a12ac5c4881f17221ac46d1491f9a620a7c15290509233388c5c3491188720fec5c148d184061922434c4ab01da01640408ebb062e2e040688d1d060a07fc5b98b8d16ea0da407e88690eee329c7ae8b79053e163a434cedd1b3e14045c58c6d003a1cb22c8c2a50b1f0f845bf42bd81da0a8c5bc823504ee01641018ebb16fa0bfc1528b7f05da244416b827b0f2a1e646618c75057a0e542c78b8502b22e4418e870901a2164403f8017120222445ba8cb902ce23422c7c05901da3aec5be82a316f20a945bf82ff046a09dc101891104f61e5466182bf12322e443218b870c5e388a25ac7c7094e128c245805901da080c48c8b9110d20c1c1518b79046a09dc02a8b8700f62e345c480e30d6a247c5c18e4f122209ec3ca879d19be1f5c3f78cdb1e9e163c25a491f96f208d413b80ed1e76064c4888b7304f6329c76d4919863a3d34255802901a1245e00f85ed0bd22e1469d8b9092230d7c0768b7b06ce2dcc69181931abd20a606f8b7701c62e2405280d300b21e4c140827d16fa08d40408b7906c60d9c5c08b731d7634b42518b9110122e12291cb910d6a124c07185e105ea033c280852316e6014c0fc891116f60c4c5be88291cd924460fc805306d2243c66d8cdd19be003c141490f8012002c78645238866148a486c2830eea3b72484c6b51f2124161fc8b7291f72dcc47cc371170108de03c860f170a015c2fe8b8f01a602fc05d80bd016e08dc5a880f101da1ff45c48b7716fe123c35c82f705ae21cc3d44237846e034c01b80670eae1d6447c879116fe0b5c12b48f981ee2e2447c848f09262e143078b9091f303cc5bb80f71712034c05d80370bc201e447c8b851b8e140447d830106062e045c886070c1a104447fc37102ea042c84d48fb80a2214c40a8b7303d607bc5ba8b8106e238e247cc0f7171200dc44b85e10eae1d7c65b881d11ee2dec307860317222e3c358862291ef08dc17f827c91eb03dc45a8b8891e732ac03348ef81ee2e2445a80d301de2d440798b7711de2dec0bc81ed006e01e405f80bd11ea2e14479829106be0194429875706021dc45c0815b06d60dcc280906691eb03cc5bb80ef16a203dc5c480d31fda36f2479c02f017e10e2477c1ed05fe1eea476c17702f223a60b68b7291cf0bdc16b8d190579226e280850d113523960fd81f703e22dcc5ba8b771b6a0b645a848db8f921dc446b835f06e22dcc46cc17d02b5235e6198c29170a178421648d19dba2dca467c63d05a523363cc8c7506ce056a3fec05901de034229ec3d7047b0f8c5c0421f971a087c2818b8b032a2ddc0f885090a1632dc1ba835f02ee014406983e317020dc45bd806b0ec21fbc11e8815001609ea11ec0d3017e02ec05c8b2b165a0be445d83071712168442684b107d219b4413884f106608f435e85ed04fd087e5c68375043e2e34403859b044a2ddc0f88596843f059c1ba87c9043e2ddc29e8b8901ee18c229ec5a11591087e0bb820b1c96087c0798225032a2dfc5c5859d0a0626345ff8d69084e1ff41f383f71d6214f2465c0f7171203cc5bb80d31706393c66787610fde12c42d08b8c918f10a4687806a918b01e41808cda91872e44460c49f17190dd61ba8b51014e02cc245816702ee0d7c4608b89091e12342498b85170e2e446ae913f170617843078ccf16f61d5c65b828091830dd45a880a70166122c0b38177117e22f61af8d5d184a10dc5c185e10e36101c01c836f1ece2dea45dc2f905fe2dfc6848b7c86eb059c0c988bb171222cc5c0836d06ea22f445fc709170922f62038c529177059c247848d170a22e66398b86916b12445c648b387c62dda457ccf71c79229e02e806300ca2de40198241007200c467b8b828a7f10a42f6853e914b038402b848d00f60a945bf88a5114e22b64398cda91530dc45bd48a7891a3364884850101c2015c03d88a5171a07c42d0850d0a0602d45b98b8b1016065c0e88b750ac61652452c2f90f8d0b9611a82f901c612a45c68b8705ca17fa3f5cb73032e2e2a172c07b091e015c17287d119b2329c66d827b03f607dc1af8b731b6a2dd2172c3f50fd610a42f68b8e85b3015c5bf80e3006e019c3ab87c9196e0b645bd82f9046a21ec13d8b9106be12a45c68b871cc644240fd81f70a02) (q (ReplayFast.packedGroup 6 0x2ec2389061098a3f2474e8f150b923862007c8c11722029c5c6849b170a003c3ab8497170e100c0358067030e00cc01c8b8318e611c46819060801f32dc3bd8771016603b45bd80ff0bc21e4c13e828116fa08cc007875916e60da45c0820316ee2e3441784970a0222e23acc1e9019a032c1028b75171a125c5c384030cae0e06169845f072a35ca07fcb8d092e2462076c0ed01fe2ddc01d82010da62d4207fc0ff030a03b61c0877101da2e04459820102b21e42232c0df01b6055e5bb803b16a103b61c087710eb207a410482070bee2dcc07e8b8501da055c5c884651c8d17de0f48209040e2dcc07e8f2d17190e063ab83810bee2d423b5c63116ed0e061c08b7f052636545bc47598eb22d443e3829316fe036c6b287590f8e2d441498b7f06be1daa3e3c75916a20d7c5bc803700d21d5c3b8863517020d7c3b888b30f2308040ff8b7319322dd23b5c7710c9218d61018209040e2ddc31a8b728eb300ec14c8b7716fe0f7431445f7807617dc5bb472f82fa2d42394c03716f10626100818916ed1c8e40587ce830f2e2c0bf818704022dda36cc18516ee0804369c17d16e5141e286842c81db03b41018b770a0e05e407fc5f716a103b65c080ed01fd1ade3ab87711b5903fe5a8817d16a22e04184823d16ee07fc5ba8b8d093e1adc01b8b79052603fc06d8b7e8d6f07fc07e8dad18ea188e3ae80688a0f141c2fbc2990c61141e5c6849f040e2dd403b81e9019a2d4406c8507215a17dc5c2450785fa188c283468b86ca2e0231accbf16e918a61f28b808c4b3e5c21b40ff81fe01dc0f483651981188e06680bb0196031c30f8b51014a0c0c18482fd16fa2e045bf82491d7608241038b7716e62dd407e8b8d02f20a4c5bc803700ca33c43ab835f0ee20a444178f2f0a022e143048d5d0bb517de03b90ed1a2a140401c85eb9aba2e0a2f2c051060e17a442e8815000a45c2051c05f003e03447208319061e2df45bd8b7f00f208ec48b80db01463be2259c30709161a42232c4b30c1e1192259c501005e10fc232cfed170910fe255843e88230c0c5c882f716fe08dc47743978166029417a83f5072e17841488f4300562de401b80670eae1f242138501082208240ba4397814a11941cb8b7e88cb0fd405984290fa61d8421180a5003e187c17b8dcb00d62df4019824918521834303817d16e61b4c8598fca87d3007c05282f501ee340441884a509422e145c88b870bce0a645a883978526227c5bc425785262de211cc0f31a39074601b88970ebe20740e88b910d62179c31141d1819a123c01b88970ec21fbc3ab877b0f92037418684a9170e2e3467c91090a06143428485e10bd617942808b8b16e608e4259884d08ca2ddc0ca81d08473178406680bf006e225c3ac87910eae1dec1868b2b165a1abc35b81d1032a2ddc1f48333188a0b5411c825683a32cac596816f22d2074407d837116ea3b7c1cb8b80857b0c6c14e829b052e17f45a88b7f16f200dc15e8b85112e1d5c3cf87c90bee033416c85fe8bef2dfc18d86ad0c7a0afc5be8c291b922e1c8848fed0b232dcc2c7c3710c910af601b85fd095a12ac62e82bd170618f444b87570f3e1f0c15f8b7d1b922e1c1df848d07e6112229fc6b10d6a141e5c784b585362dfa15ec31b09561ab215cc299053a2dfc3e08b8e82b700ec5bb80e102f601640ad85e10be217b45c88b8f114a2e1c15c80ef0c610ae62548083063a03445c682070a1a2dd403b8d351cce2df417c914f16fd056e11a803b16ee05ec0f6827f0f3231d47f6815a84b308d47ae827f05f217b45bf819d854a2e3a0c9c365046a0c1413d879919be31d466d800902a9060601d88b282b30d945b9403b81c600ec5c080ed8532163a071c0ed16f612d40c08b8b033a038c5c2886918da334c5be801d00662de411d8d8b0bc21e4c3ca879104ae0b5c48f8b7e81c706045c58b8d1a622e0c25a8b7b02b22e3c00f80ed00b217b41f8849b08521f4466c8ca70fda1e4c5be831703262dcc1008d1d21b212a45c48b8704b22dfc07186b90571064e5bd8159171e17b40c08b8b1a622e0c1f88b8d093610a43e88ca70f9e31d41b3827f001e35220c0c4b516f605645c7801f01da01642838b8303022e242528193170a0fc415e8b7d1d760c5c5c08d1d171a2dcc24d836919650af60ac8b8f096a06045c484a5003e03b402c853f06220af45bf453f96f612942c890d8830312d45bd8159171e007c076805903022e14255886916fa14fc06885919a3a080c0ff8b73170242945ba453f896a0c74188858f1701064e25a84ab02b22e3c00f80ed0a7e2dcc0c98d1d19a60c44154453f896a056428380ed0a7e334c65c801d20a2362a29fcb7b096a21a45be84ab02b22e3c00f8177057a2dfc69b831116ea07fc3fe45078a4e12d45bd8159171e16440c98b7306ce1c8c2838b8903022e1425583fb1b161cb415e863516fe296c490908c8a0f05645c785910e462dec0c98b7306ce149c397853f170a17b42838ae314b62b3c4588a768a7f12d42c8819316e605dc5bd886918be3d445be85e10a021e4c48288cc896b05645c784b51a622e2c3918b7b172217a429f8b791de21e7440f86248b23010c3b5453f896a34c45c58159171e2dec5c885e9060e0a7c5bf86b30b2112d60ac8b8f16f62e442f48307096a14fc5c585f7053e) (ReplayFast.packedGroup 6 0xc1c141807900f62df45c3830b0486129c5bc87fd01a22d440798b7704fa05e421eccb70eae018a141c30700a6124c06e823319b6337c1b3828284f30c1c28685f112190936029805511522dca008c31b006e0374030800f05362e3c00f843d00ce34043ab80f306561f243b8880716ee06141268b73029e004413c88ef16fa1c3429e8c28849b2ddc126823c89030c045be424d8636003c1b88b8d0e7a12440f885a10b2e140447f824d0c0e0a420a7cb77001e053c0f68dad02aa067c5c0835f07be3234788893287c707e43ad805301ba23145be80810eae003c0048815060a0bec5bd8b7f05322d44149829b16f22e3c21e8d0107c603cc5bb443d895607445c242798bc2183c3268b8484b300dc12b420596fa36145c041ff81ba12b45c383bf091a12c20cec4ab001e0c443fe801f033907a600f8b8e832f2dec11a8b851dde1e743e98e69171a140c28687ea83130c4467141818d0e108c30b8b7b0bc200ec5a8849d03160604778860483031e7465b87d30eae10a4003806882b7065466a4157854a0a6430b40ff85362dea076c07905ae1ea2070c2a503262dfa020c00f05ea0bf43fe8b7e801f003c5c488b5001e2e2406e804101c22ddc07f8b5102ae2e041048b7302f6081c5ba80ed16f60d9c6a9877707d6329c5bf829f22ea2de20abc0e1116503fe0708b77001e2e2406e80ed16f603fc03b800100122dd4102820716e62e040bc8f631b4d03fe0078b8901ba01040768b7b03d21d941828b810412081c07f8b7316ea038e03587570ee2354a070c00f171203740768b7b03d2038c100820316a22dcc7ce8b8081bb0374070815680e300ec5bb40418bc201c45a8803b16ee01045c2800f171203b45bd80cd017610e421e8e23003a0fec2028501170e120465c807b1c9e05dc0b28b7319922e041038b750aee2e342b18ab280e317840208b8503d2033403884391c460fec5c38b8300f600e4679407181da2dec1828279170203fc0c386348083003c5c4804116e608045bb80e1091e08145ba807703d203b45bd805504122e0418288150fd22e342d0807116a212c423080b5101603342ca85610ac62e1c6798ee300722e0a038c0ed16f601540078b8900822dcc1008b7701c2123c1028b7500ee07a41048b81060a336c66f8cd90176056c0cb807119720d7c0219141170614046b4415b801e2e240208b7304022ddc5c685a1171616d40ad8503127e0594564415b971601040c48b7280833fb4020407181da2dec05d8cd31eb22de2020c00f171201045bb80e1091e01c45c0820716ea056c0bd90ec82b703b45bd82f916fe01c45c0800f171201045bb848f01c236f45a880ed16f60a7c5bc836702b501c60078b8900822ddc24780e11b7a0602020c00f1712123c0768b7b01c607fc1018b5116ea2e345c080dd0a1a20fa007c7910a0a2dfc0078b5101da2dec0208b7304122e04878888a808301c40078b5100761e442828b7f00822e3c0768b7b0176053c1b381a1053e2de411a827f0db2007465c40718f2214145bf8041171e003c5a880ed16f6033405d829f16f243c411a8b8104122dcc1b3827b04fe096418385e10db22e145c8801d087a1b2c03884c68f23003c5a8803b16ee03b45bd879918ea1e445b9817b1aa62dd4103823c8f2308245c0800f030306045a846d98bc217b462c8b848a0b003c0ddcb51032700ec2ff4041801e2d4401d8b7701da2dec1528b7f05f2037c0078b5105462de401d8b7701da2dec020817b16e60824102850517022dd45c68cdf00ee188c730404181da2dec5c68623032601dc0048b75040a081c5b98b8103760da43ba80408c47126c36c8b84808303b45bd800f16a20a8c0204193801e2d441518b7901da2dec02a81e9016a1db463a8ca70a0a064c5b9450581da2dec1048b8106c63d720c9c00f16a20a8c5bc80ed16f601540f481bb01fa081c0c98b80837703b45bd81e91af5003e0768b7b0a0a2e04104820701fe2dcc5ba800f18ea354a007c00f171e14145c08b8d01fe081c1018b7701b2188c5c286d916ea01dc0768b7b00aa07a43ae806316f206ec05a46d9893e125c2fbcb910bee2e1a0ddc0ed16f60be40dd46238a0a2e041038b7500ee080c5bb80d9171a08245b980fd01fe003c5c780ed16f607a424d850d1e5e3c9c63a8b7f0eba018c302c2a116f114162828b73040222ca2fbc4031e9917961f28b768a0b1b640768b7b06d20c140f485050f222ddc06c87ba8a0b1ddc65380ed16f60da40078b8f03d2186c7ac80db16f206ee1508b7e801f03b45bd800f01b22ddc10081ff04062dcc5ba8b8106d21b643c88ce918ea001431140c78d96131a007c00f01da2dec0f480c7170a17b489c8305170203fc2fb8187995a01aa063c6d9018d03fe101820916ee05e45b940c781fe2e1c03d80ed16f62e3400781e9019a031c06085e51722061c5c581bb199e018c0328b8316f200cc0028d5d07f6317c38c85110bc2181437b885d1df20d2417f8b7f1ca22df20ddc07b01da2dec3ab875b0ee239845c08209040e2dcc6a98b74830f03b45bd8b8d00d61d5c3ad87711cc22e04104820716e62dd428280fd220d03fe20180ed16f6187c06680cb1c4631cc63c85e101fe2e0c01c80670eae32dc3c98b7d030e31f473284db03761d6612782d2830f172432b861481ff31cc7118403019a))) (q (q (ReplayFast.packedGroup 6 0x2e1c114c43f091a110a10ec1af042604245ba81f500e22dec02a8077021a042c00a802d016a2e3424d8b850c16362a109c021004a003c06980dd01a212945c441af82122dd40fa83cf00e22dec085801501f60084012802b001e2e4410e80d301ba03445c484a309422e145c68b870be2158c1bb8503171606bc41587db226a0e740e4c63d05722df20d7c0dd17122e342508b870ac6029c3c0880b035e16540e4859b042608a45bb43779cd61c8c425421d972204245ba81f500e22dec02a8077002a0ddc460876d016a336c653880b19b208742808541170a17c421780131a091506280810916ea07d40168515171a2e2c72e8d91171108760848b7500ee00540fa807116f60154460876d101a00b45c6821d0be210ec5c2421d802a44d431e821c86ef1c4c1bb421d82122dd41e7807116f6042c01582b916fa0d8c10e4377821a042c74642b987660b4a10eced70f321ef46e6407180e20dc41bb8021004a003c10e80d301ba03445c484a50e8d08762a08b8502122dd40388371170207d403b8015043a2e2424783e116fe0a4c14c8b7916a200dc679421d82122dd40388371170215045c2821d17220084012800f21b222ca10ec05703ea01dc00a8021004a003c24e80b50ede1e0440587df05722e2410e80d10b27392c07b876a843b2e2424e81f501f62cac59684a1170e2e341fa8563035e212c22685950a0618fc10e42b9893a0ae45a887a505361d442f38b8e8a8301c41b8810b021a0ddc37b8169005a182421f874680e30434085802b052201c45c283e98c12184437b4071821a042c015829101562e442f0810916ea0054038815716a2150402083e88a83127407d802b01ba036c5c48b7f09420a6c5c38b8d171e0fd42b18429111e1f2c5be877d0fae3b7c29ec44d09030e5446743e98156055c5a88b91093a178403b875082af108c01d81570ed501c6086810b00560a440558b910042009400780d100e22d4415c80f1171101c60128021001e0344069810d021600ac14880ab172212742f0810916ea01dc00a8070814b0a5c5bc40718ea201060fb8b8c802b0bd40388041172200ac00a80a50d460a420c3cb891c9603c45bb8b5102f201aa052c35f00822e440388015015e029407d83e916fe0bec5c0837116e6061c5a8829d052a3daa0c3c17d030e05521f4c00f05260a6414d8b7916a22e3c00883e9171101060208b85002a02cc05282f500561a1c18482fd17022dfc2408b8707ea14f41b88b7305320a6c5a88b8f02fa179c463453d970a0a4414985e102ae2de444f8b5089030bf45bf804100e2005417a802b09020a4414d915c890301c41818b7d0cb20bf45bf830917020054052835f068e0dc41b986f716e604445ba829305322de45a8803702fa33c2020c071002a12045c3853d17220c240208b808a7b00b40158e470c1e194c1a3853c8083009417a8021001e12045c384a701a201c400a802d003200ac18182fd00822df45bf86591cb2150414886030c220cac1658f99191a3c4447f819f126515062408b87094e01c41818b7d0cb200b41a386248a7b3e5c21f44c9875a2dd2259c021004a03c468b4481802a110401684811722183c6c5448180e20cc63438df080e3005417a80fb00420094007807117220c2418182fd17022df45bf8f8309920eb41ca82e916ea2de414d832b05322e3c0688b5107d200dc5c481d1112e2e143ab84a70ef62e3476f8b86859b0f5c5c040ad86620572038c01505ea03ec0158071095612a45c28b8d170e02b4148835f059a2dcc2868d49066331dc88442cd8056005417a80ad05220424086837706e22e048248480846f0d1c0848371076502b63548071802a0bd401080250056003c068807105a62df417b8b7f015a08dc12b40ad86621ab2038c02505ea008400780d1002a00b400c802b069201c405582910d5a0cc41eb87ff16fd02ae303907680e300b41ca801505ea03ec015810d09c604445b9845f16ea2e1c03885e10c1e2e146868b8c80e30a441eb8ef71fed005605282f501f600b400c8021004a00ac0078b7b060e0c1417c82ff17222e045bf8b7d0a0a2e2400a8e590ffa2ddc5a88071072a0d241d68b7501560b3463f8cc516f21ab401b8b8d0e7a1684056810d09c62dcc22f8179170e018c83d8ede815b178405980a50dee182c5c28dcb1dda2e1c230854081572e345bd82ff16fa0c1c5c88657170e18f41828b8100e20eb45ba839505f22dfc0128015004239645bb8505171202cc05780fb005a16842b18edf0f0a1f7c407844d0b260fd4280872d170901c65bd82f916fe003c01282f5002a1ff45a883051702008472c8b770a0a2e2417f8b7d060e2e4405980a5005a00ac169865507be0d1c7cb84b30d462e34086843f16e643cc5c2401596f60c1c5c884a9170e12ac5c283f5171a00842828b8905fe2df417c8b7f060a2e0405980af015a02ac17a80fb00561a9416682d305d20e541d68b7916ea08d42b18edf0efe1e1400a880f006e16545a885a100e114161838b91001e129445d44b38e7a195437b448d8952194c732443d99d600bc21d42838bd20c1c13e879d0f7e12ca011c5cd0bc21a1c017802b001e03740118b7302ea05b476a84350e3205dc1278245049639c45be8b7916f60a945a8843d11ed008e2f08023050e2dea011c3f901ba08cc0138023001e) (ReplayFast.packedGroup 6 0x14c00a80fb016a31d406d81f59a922e32084d0c7056a184c37881128033042400c8b7b0c1e184439f41c989462e220d8c07106ce2dca0aec30f062a2dfc5be8465110500660388b7306ce0062084c02d087200641af807116e600ac067829106ce2dea00cc109171a01c45b9848b03f6128c5c480dd01f600542538b8700f633040bb80bf003232e4397410980e22dcc00a802d0032003c21b84390a0217840d88b8902122d4401d84b301e22ddc65c81ed051605dc4948b7a821304245bf802d086e137c280843900e22dcc07d8b8d03f6057463a817d08ca17840388b73002a43bc5bd83e90c1e043c5c88b75093e43b2084c1b117120084012800f021203dc0c488c283632e3406e802d0872178421b84df0a0201c45b9801501f607ec2488cdd00ee243c5ba8b7b021e0fa20acc15900cd06be6e08159800a09ea084c07116e603ec0168109061a0c3c1858b7b17022df421b84390a021784769810b8eea3b5a084c07116e6005407d8021004a003c06887fd01a603cc5a88b7702f207b40aa8cc118ea00043ae806481b70564038c01501f600b4084810b021a2dd403b807101b606bc5c88311063a0c5c18d8b7f17022df45bd8465073e01540fa81b1170a2e341148b871dbe125c65a41b180e206bc5c8831b16f60c745c0831716fa35d403881af17220c6c5bd805502122dd418e8b81062e2df41cf823b06222dfc23280db019e01dc00a80fb005a1e5466f8cc30efa336c16081b1092a18f40e441f580e206bc5c8831b16f60c5c5be823b06222dfc232831d1702033c0848b75021a042c00a85e10c162e141ce878304f906be03881af16fe0c3c185830d17022df45bd81f50f2a08342f083631dad08360fa879500e206bc5bf830d16f60c3c5c0830b16fa08345c283631079083603880cf1a4107d60848b7500e206bc5bf830f17020c2c5be839f061a2dec11d80db019e005407d802d19861df416081b10c7a190c0e4c56108be2e1a0d7c071035e2dec18c8648835f119406d8071019e04245ba8077002a00b45c6849f035e2d440e48b851ac211944418b7d062a3d2c5c041c988ca17c4798880916f106be06d805502122dd403b801519b633643b68ca7001e06bc5c285f11dde216c009800506be10bc64f850102ee05ca0d7c0db02122dd403b801500e2033c0c0c76519e6178406fc0391221036e084804180822dd2038c10916ea01040128021001e036c068818116ee392c06f8b9104722dfc35a849301a606bc5c0807116f604245ba80770392130a0c0c0df172223040848b7503d607240c08b8701be2e440128021001e036c06880d300e22dec02a8077002a03ec016802b016a1db43c0880d11061a4c5be863d070107260e48b8501b600b46b041c983022e1c06f8b91004a008400780db01a2034c0388b7b00aa04245ba8077021a005401685f1093a07245bb81eb0eda2034221863d0d25060606f8b91004a008400780db01a2034c0388b7b00aa04245ba8077002a03ec015849903022e142f881c916ee07ac05a876d11061e044068b8d16fa3b7c24086928393034c01d8f7916a1060606d802d086e037c5c88499004a008400780db01a2034c0388b7b00aa04245ba8077002a14045c681f70ac602d4405859881bf0094010800f01b6034406981af170201c45bd805502122dd403b810d0216005407d802d00561cf437b8b8d03ee037c5c384970ac602d43b6876f0f02202c65387df1dbe16641ca850103020b4c5be8d471975060631e85c9089a10fc1fa8b8481bf194c22140db80e22dec06d81c916fa08ec245805502122dd403b810d002a037c5c284a709562e342bb8b87172207dc2b186430eda21746f88ca70bd232ec5c78dff0c7628d41c28b1e81bf01c45bd80db03922df411d848b00aa04245ba8077002a03ec5958b2d01be2e442548b8d170e07dc2b183f5016a336c3b7885d0f0233643ef85ef0be63b7c884844d07320e8428486411889037e245810916ea00545c685f103ee220a06dc07116f604245ba810d001e03741098b891722128c2508b85171a15dc5c385f10ac6037c5a880db01b22dfc5bb815b1716060456940df96ea03745c484a1170e2e342b184a3172200ec5bb81df01be2dfc443803b16ee037c5bf8b7b01ba2e242518b850be22644106829f12a6065c5bc41c982122dd4020848b00e22dec02a810916ea01dc00a80b50eda336c3b78781194e33643ef81c9172207d42538b850be22204245842883eb04245ba8077002a122c0388b7b00aa02d43c0876f0fbe072407d802b170e37c416983951dbe2e320e4c48b01f600ac25584a9170a2e345c385631dbe0fd429e41af80e22dec02a810916ea01dc085801501f600ac1e781f5035e084c10e87810572122c25584a90ede2e145c68b870fbe158c76f83f5073e072422642b9843a1e040d7821302122dd41e7807116f60434085802b06ee17843058b85073a0ae45be439d83ea005407d802d04760e7c4418793036212543ca8561170e330c22f863d05810ae635182b886ef06bc109810916ea01dc00a81f500e22dec02a802d021604341bb876f0fbe08743c083cf01f600ac5c6839d170e158c76f839f16fa0ae432a863d0dee11341fa8b850a3210fa1cecb75073a110e22f84590afa15c21cec0550c7a195c3d08b7c86ef2e3424d8497170a)) (q (ReplayFast.packedGroup 6 0x224c25b417f85f21194006800f0eb6337c03581af02ee05fc0f9c35f02d906c61fd8465112a12dc5c786b51e9a2e420d4cb7303f211ba0c4cc5f1705056e2e185dc81b303645bf84ad171e056c72585fe82b72dfc36384a5001e056c3a681a901a202045be818916f617f475386ac8353016402d8b51034605fc435418997161d3423286c7094a06a465b875707d62ddc01d818883531e4c65d85e106c60d9c3568b8116e63a9c6c3418996a2061e0c5806a82b71b1c25284c716fe16b42ff41098f362d4206ccb8f0d8e129407b81090bc20a942fe85fb16a22dec5c284c5098e042c0ad8b8b0b5a2e345bb862301b206146df91431705056e0c5815b170611c45c3849507ea10a43e9876100d20a84394415b80720fc4007818b1ebe01a45b9875700b61f2403880530851042e2628583098d04265c784a501ee36e43638109098a131c33b85a682132e3c634810900b2016c02e8b5116e6068c0bf8b7b10de0d9c15088671bee2192084cdb9001e3a9c038406180b601842328b7f01ba2e24069800f003e04440c4883102122e445c287d10bce207408580d916ee03745c4800f02b5043e006800f0a02140c0b781951715029e5c686d316e6007c2328b7f01ba2e240078061022220c45c280a7021e0424283805d0bda2dea087c7cf0fa631d43b0810f1e5d04465a8846516fe0c345bd8311172217a41858b7d0f261e7440f879910161ef41878b8101b22ddc0888187032a042a0c3c00d001e05bc0b6850106be2e341ea884b0f2e0e542b080aa82232dcc2328b7f061a2dec1888b910bd20c2c5be8793196e1d5c3cc8c75061e2e040be8dad021f000c034410b884a2e2a084c00f01a603745c4801f08ca2dfc0c48b91106203445c284a11c760fd45c340fb80a230a47a18b7d16f201e41808037193d036e3c6875e816b1e7c06d80b516f9036e24c84b504920c6403d831f08ca036c14b8c2906e209345b9881503e62dd41d68e3505a619e417940db8f92003c2f086030bf218045c283f5085e140447f8b7310722e3205ac643096a0afc05240ab838e2dd2038c0f70311014e0068027002e00a4041801f170e2e3c24a8b850bf63baa00cc31b063a2dec4168b80801b00645c28709001a2e3200ac17d00d5003605a8b7500a600341af802b02162dec18c82910222043c0558ec8801b042c5bd8053063201c45b981fb00322e1428680b516ea0444087801501f600ac6a487790fa6036c66e807900f600345be8b87085e0eb42f08f83052219641b986f681b700645c28465042604245bf81871721014e0858b7b00322e140108025001e2e0406d805301a603742328b8916fe06241868b910212061e2f3817b85362e3a029cb8100322e1407d807116e6036c6a487790fa6331c0858b7b03f6143405a8b75021e014c00a802b19ba23140068b7d085e0c4c2f082910e2e0df20aec5e11e35042e0d8815d16fe00645c2817b172217c4085807116e607ec286801501f604244878cdc821700645c2807116e603ec185830f16fa2e041b4810b1a9105ee0ae8b7f00e22dcc0fd8019170a143405a8b75002a03ec00783110426061c3e68cdd02f605dc1af836916ee2e0407983df036a089a0c3c0b516ea00b4015807900f62df40c38b8682f705745bf8311042601c45b981fb00322e14286801501f605ea0aec07116e607ec00c8b850a1a005407d846502ba2d4401d8b77043a2e440d4817b82f61f320d4c02b00f201ec5be8b870352195c8a4421d88ca01c45b981fb00322e142868015041b17c40ab41a9816a2dd41d6862882bb11940ae41878952195c16981bd08bd05760388b73002a07ec3dd4157902e44dc21740b582ba055c5c880b516f601c45b981f3002a009400783110426061c3fe87bb16a1061e0ab8b9100e22dcc0f9807700322e140298015091612a43b78b87171a1f4c1fa850d084d05760388b73016a2dec1b38019170a1c245bf84650439055e05a8b7b00e22dcc0f98019170a00542f8849d02ae061c5bf846504520da40ae8b80830f055c00c8b85016a2dec0388b7306160c3c5be8b8104760da413c8b8c82af00645c280b516f617c40388b7302ae0d9c084415780e22dcc05a8b7b06ce08a2084c019170a01c45b980fb0042009400780d301ba03445c484a1171a37145c340b580322e140388b7301f60084012802b001e042405a80d301ba11945c48b7f061a34040c4829109422e445c6835f05362e1c5c785e71b8902d60ab807116e602d418c8b8106ca087205ac07700e22dcc0f9801500a604240ab80b518ea00645c280fb00560a441af81f482af006445f41098352083418c823900e22dcc0f9807700322e140298015030e2e440848157093a0a5c5a8881516f21d5c0be8062830f0ad45c481a9041a0c6411c807116e607cc03b8019170a014c00a8021004a003c25280d1030e1d5c3848814856b06a41068319047217840388b7303e601dc00c8b8500a60054247876f0fa6141c5c64239803201c4232821316fe0a6c084420d841a2e3c11c8465096908e65c0820d171e17f45c880db045300645c2849d043b00645c2807116e601dc0f980fb002a3fb466e420d970206a400c8b8500e20084012800f0c3e042418d820d0916123c0688b891c9603dc5bb862916fd083603880190352187c084831b04262dcc0f98077170a) (ReplayFast.packedGroup 6 0xd9c030410f85fe1d2a070c0a7001e020c6808b7b17122e140118b8f01b71b2406d8b90814f2e1402c8023014d036e183803b16a203747bc40a7971e00ec5a882a105362de45bd8037014e2e44778879d196e1f4c3ab8f4916ee225c5c484a1171a2e1c41c8e6b021e2dca053c03b16a200dc006800f01b22e245c680dd1b8e226c1af806080b3008c5c7803b16a201645bd82a116f2029c5c285f11722036424180db1711029e0538023171e17840bd8b891ca6317c71180e082f7029c01d8b5100462e3c1508b79006e01645bd85e102f6122c25384ab171a2e1c5c88307032e2e0c1fd843b1b6601ec06e803b16a200340078cf303f607dc0fe8b7316ea2e0428c8517038e0eac2e94197895a0efc17183f3112e1a243ab87c3089105ee01d8b5100462e3c1508b79006e01645bd85e1001e225c3ab8cb721e22e041878068814f00ec5a88023171e0a845bc805916f6065c06780a7171205ec19980db85aa036a0bdc0dd091600ec5a882a116f200dc2f08051001a003c35786c917220c1c2f88b851c462e1c5c6807b02222e2c0bd8c9f0f7606760bb81bb16e5065e02c8b7b0bc2008c5c7800f032e1b241948b9100d217c45c24197832e2e2439c803b16a2008c5c782a116f200dc02c8b7b001e06745c2805f1a0e0bc41998897061e08120cec19717121ce401d8b5100462e3c1508b79006e01645bd85e1001e17c45c88897171a120c3ab82f10f92341c8a7805b170e2dcc2869108832f008c5c786d10215064e4768b7682f707c40fd8b7716e616a477341118b3a360444b40e18d02121a06dc235006e35bc44b406980be01a406840a78bc2003c06c8b910be22e14251883100d300a421c405982f6008e01d8b51001e007c01185e100b22dec02e822905262de40348b850bce2e44038819280d30c3401d8b5103d2072202cc023003e003c2f485ed17222e141888d388047008c469802300be017402d861f11623f8c02c4061a2ea00dc4794059804601745bd805b1eca2dca011c0591722007c01d800f00462dec0708d0701a22df4088830f00f21e4c5c08cdf118239845c6402380c201645c8801f00762d44006800f1a02008c5c280db171212845c383f51c761f4c3b0828d05262de401b819700d2029c06fc17702d9036e06e819704ad008e186801f001a003c41884311712036c01980c9051e008a06dc03b16a20c3400f800f10622e2435880db112d018600f803b16a2003c06f8b7b04520c341498b7900c2065c5c2883103d22e220cbc03b16a200dc6e58b870942064e0e88b8881bf01645c8801f00762d44007830701c2341c0688b7d02221e4c65b875701be2e1424e874a81bf00ec5a880df00cd0386183801f00762d4400780cf091601843a58b851062129c5c48b8d170e1ac43f0828303ee07f411d8b7517022df41d68e51046a2de2030c03b16a201840534059803e00ec5a8800f00e20c445c480d101ba122c25584a9170a2e1c5c68cf900f61f4466c8ca71b9600dc5bc829316f639843c98b8116fa1a9472883ad075231fa02ac8ff170100ee0708b8f003e00ec5bb800f03262dfc02a80dd171201640cb883080b3064c5bf800f01c22e3c00f803b16ee01643fe8197861e08f20accef3038d01665c2819316fe0a7c5bc829916f6003c0708b8f003e016402a80dd171201c45c885e91de21e743e9800d09422e1c5c68e6b107214045b9819702dd01560c98b7f053e2de414c8b7b046a03bc0708b8f003e00ec5bb8059001a003c0f787fd091601540578505060e0c145c48b91170206740ac8917170a2e1c5c683f50b4210a43e787d11016329c13f835f1136165a02ac0e1171e007c007819316fe07bc3fe848b05322dec01d8b7700aa2e440ce8b85171a17b40f8913880ab03845c7801f001e064c5bf81ef0ffa122c14c8b7b00aa0a7c5bc803b16ee17a47788cdf115a2e3c5bd85e90d0e01ec46a8b87094e185a0f7c19316fe0a645bd80e1171e00ec5bb82f506220c3c1858b9117022df42f481ef1182220a0ddc51502dd056625483110ff9015e5c28b7b00ae2de41198b9110f606ea02bc2f900ae0374245800d001e21fc5c884a9170e2e3403d83f5054a44e43b6881519b617b4653875719b22e3c213889b06be056443e42a5801a003c0f881fb16ee2dcc01d810f16a244243e887d3194e1d84035815902ee07ca119c2f9063e12a45c38b8d00f6037424580cf001e0b945a8803705b233cc0f88b7681db0c7c5c884a9170e2e341fa807b0466015c06e848b001a003c5958b2d04ee09041248b7916fa0bdc16b82a501da1db466d8e370d721e8c66c82bf084e10a4322889b0a16142428685f516e60e6c47c42a5819e003c12688e484f32dfc35c84650956129c5c88b8704f209041248b790f562df213cc4a7170e2e342558b9108ca0034148824d047206ea126c1fb03fa23ea11cc05100f60bf4245890919e6393c01983fb019107a65c6849101ba0a4c5bc803703d212ac2538b91170e0a6c5c786b100ce0b8c3ab876117061dc43f783fb096e16745c5843b0a021454288851316e6092c0fd829106be23620f4c229053607a2114c00f1a0200460798b77030a0a4c5bc803701e62ddc07b8b8901a600440328b910ec214fc3f7884d1719087611988e716f9084e5bc80bf017a2dfc10986ad1b92228a109c0d30d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c5c48041170a017c011800f00d210e472080d1086e2e0418b852280d3014c5c4801900822e14011805916f6119425584a717222e1c35a807b011a10ec2f0806909862e02046c501004601645bd82f908ca00ec5a88051003201045c284a7170e01ec3b787bf101e014c5c484ab17221ad43d482d5171a033c02e8b7d1cba1a3c5c5863d0a22144c8b0405d80a62e2400c8041170a008c02c8b7b05f200ec5a8846500a201e44418e6d19b61784406875b00ae2e0c1fd8e231b162e1c5c886431aa9015e01c889680a700640208b8500be008c02c8b7b05f200ec5a8846500a2003c251805301b2007c068831716fa01e402b8cdb11061d6c2f08dc30311015e0298041170a017c251800f01b2007c068831d00ad014e0208b850946017c01d8b51004601645bd8465001e028c02b8e4116fa02342f08c5f170600e402987d90eb6337c03280a51975014e0208b85094602342f0843907de014c5c38b91001e017c05180571c822df4321805d171e00642248461098a353c3668b8d03e216ac5bb408d80a62e1c5c88041170a128c007805f0146015c7208b7d0c8601645bd823b0032008c17c800d0f261e543ce8cc30fae1efc160868d072a1abc2628461011a15840d680aa8147008c02c8b7b05f211940298b8700f600ec5a8801900822e14251818080d30064011805916f60be401d8b5108ca0144006800f10ba216c002835f06d2327c06f8b7280bb014c5c38b9100822e142518019004601645bd82f900762d442328051001e1acc2f480a3180a015e3f28b8080a701045c280530806128c63c874680a701045c284a300be00ec5a8802300b22dec0078e4116fa388c2f0805d0f262e0c65b80390eae370200ccb8d004601645bd82f908ca00ec5a88053003206a45c08041170a017c0078491093e125c5c48b91170e0c74666401980a62dcc2458041170a017c011803b16a2003c4608b91171a124424b8b89170e333471180190d3a347c5bb405380822e1402f803b16a2008c02c8b7b001a003c02b816d02de0d7c28b8b8d0922127c24b8b8917222e1c0298403199a0c5c5be8cbb196e1d5c6e08dc300662e0c6118ffb18bd015e0208b8500be00ec5a8802300b22dec232800f02ee2e34248849f092e2e245c88b8700a633340358d2d062e0812020c00d001e0104058805700d214040b7837502e9010602c8b7b00822e2402d802305f200ec5a884650e9502961af800d001e05dc0a888e8810706540b7405b8be2016a034c70900822e24011805916f60be42328157041a016e2f680d91721015e011805916f600ec08440418846008c02c8b7b05f200ec5a88465001e21ec02b848f172201045be8081062e034402d8b7307f2217c028881519b633cc6a5875719be0014035815304f5010602c8b7b00762d44011887b1722108c02b806917020c7404183f916e6361c03f8040810701645bd823b00f2123c01d8b5100460be42328051001a003c40a8cdb1a961d5c66f850100d609ec0bb8153010501a602c8b7b047601e4247803b16a2008c17c846500a200340078069102a336c6a5875719be1404035827b02ee0da4041c16f16e501a6247803b16a2008c02c8b7b05f21194006800f03f22dcc034827b0f3a32dc3ab8dc100d6001c0bb816f0a02365a034c05906c62dea02cc05906322e04030c3e10045017606e86950559016602e800f00b22e246668b8700d201845c2406980b22e2402e800f09460344014801f171e180c6c84061971a125403d805917120174011846500762d440308b8f01b22e4417e806919e600dc052406980762d44006800f049a07f40fd8b8116e602d40b68757197901861fa802308ca00ec5a8800f003e03442528b910bce1acc3d78e3b103a1f4c313876110e9016602e8023063e00ec5a8800f00c22e3c00f80d100b209e45c287c1172203b42548291171a2e1c1af824d0b221434056910900061f4c3b0889680b300ec5a88b8f00461194006800f00d22e1430784a7086a2e445c68b87051a0a1c0ba8059047101a62f0848b00762d4401186b908ca003c3e08b9109522e345c38cf919b21f4c3f68761112a2134035859b16ee05dc117406180c22e14011831f052e2de401d8b51006e225c3af87ad0f4a2e4423282bd0d5e020c0348b7c81070bdc191406980ba008c18f803b16a2003c885863105b22dda030c02308ca00ec5a88051001a003c301829716f22e3401b849100c22e4421e82fd0d6a0a44088835f049a2e2c7118b8700f61dcc0ce8c9e80c3180c00784ab00d101660fd8b728047020c5c48b7f00c2017c02c8023171e003c150829b16f22dec0538757196e23dc7788b7d172212ac68340a780762d4401b889681072dfc0118b8f0da2018425180d91722003c02f8d0716fa0c0c0858e5308c2016439d847308f62e1c5c184990c860fcc22487dd101a1a4a030c023171e03fc5c28023171e029c03086d101b62e1c06e8b8307e203640418b9081bb11c426240db970a008c03080d917222e3c1fa8083994a1812030c0a7170a008c5c7800f171203740418b7d010234045bd80db00c1020e0418b87170a2e240118b8f01fe016401d8b5119f21f44653879281072e145c4848f00762d4406e80a700b2003c0418d0116f60384030810f16f9018602c803b16a2003c1858d070666016c1748b7316f2) (q (ReplayFast.packedGroup 6 0x32ba005c00716e600140798b7703da0026069803b16a201446b34001800e2dcc00280d300762d445c081f900022dfc0798b7702f2002430d8b7a8013001c5b9803b16a200140008b7f01e62ddc0bc8b8101a60a4c5bc803710a6019400486b680030014069803b16a201440038b73170207e40008cdb19be20543ab800b16f60da40d7400b8016001c5b98b8103f200ec5a88051000a034c00088150eae00445c18013006600dc5bc80198482001405e80b9016e00ec5a8800d052217840188baf07f62e1c42b8b848027001c5b98b8103f200ec5a88051000a034c0008cd0802300ec5a88039002500060058b81000e2dcc00280b900762d44006807900f600040048b7d170e00445bc824319962e0c00987570ee205f46d64013800a034c01d8b51001a003c02b80651c96064a008cb8100762d440038b7302fa00ec5a88009000e2dcc0fc800501a60d9400c400b9702002c5bd801100262e0c002800900020d7c0038b73017e008c3ab87711da614046ae81f51709008e01d8b51000a034c033401982aa32b4031401380220024000835f000e2dcc0fc800501a600ec5a8801316fe03cc5bb81791ce60192009c0110012001c5b981f9000a004c72585e480270d7c0038b7300762d44009877102fa0552009c03b16a21d5c02b4011800e2dcc0fc803b16a20d7c008877316fd004600880048017001c13b8378800f001401d8b51000e03cc5bb8185004601045bd805300160c14166400b80822dec0098cb700460d7c65d8b7d000a001c02980190e3a01540798b7701a600ec5a8805104f6002c40a8f7103d6132202ac00511ea001a029c04116f6004c65b802306be32ec5be8807000a001c0798b7701ee2e2400c850101a600ec5a88e5116f2363447a80af171a16842cb4011807600445a84023804601045bd4023801e00340b68005000e03cc00c803b0046004c3e48005000e03cc5bb80f71712006428080d300762d442478e69221210b45c88b870bc217b45c7914f16fa0bfc43987688083001401d8b510022001a011c1a70a2a2e12009c757000a001c0798b7701a600ec5a8818500d5001e00c8007170a2e3428a8b8b00762d445bf802316f60014069817f0fda004c5c484910b3a12c425b81b1112a393c35a85f7171d004e5bf800501ea17fa003cb7f00462dec17c80190a0201043ab87c9196e001c02d827d002610aa003c0531716006428080410eae1f248848b8716fe008c5bd82f900762d4400280d31ef22e443b087ef196e1e7c05e80b9001a003c5958b2d1712123c6b48a79084e2e0c2f085f30bde001c00983f704f6084c665824316fa0d841b186e9170220946a18b8d1d660442029c0410eae32dc3e48b7f00462dec17c803b00321404002800d001e2e3424d8053084e016c00980f904f606540f9404180762d4400280d3001a003c0208cbd02d901065bf802316f60064280835f171a0be401d8b51000a126c02081f116ee392c44b81af000e365c3ce4041800a034c01d8b5100a2055c02d8b891a96000444b402396fe008c007800d0b1e05b2011cb7f0032001406980bd017202dc01d8b51001a059c0208b850a2a145c28c8b8b04962e341488e470866180c5c88031171e127c01986b30222008a020c177000a034c01d8b511aca1f2400c816702ee2dfc2808b8d0936010417e82f71722235c5be404180762dfc3cf8005017a003c0208b8100a61784234829718520a4410e8b7880a7126c3e4842c8083126c3e4800501a602f401d8b5100a207f440a815d01f5006600c8b85001a003c0ba816f02ee0014069803b16a201ac10f875680330034007817502de0dd40bb8005017e00ec5a880190106357402080f9119622e2020c00d001e05bc0bb8175000a034c05f80b900762d4407b88bd16fe314c61288bb05f6172c38d805516f50066006800f02de001401d80190047392c0d34019801a003c0b78005007600640118b7e803300645c8803b16a22e2c006800f02ea05bc1ba8177000a034c03587610fde224c44a81b1171e2e0c2fd913f03fd00660208b7f05fa0062020c03b001a003c0b78005004703cc0d3401980762d44006800f02ea05bc1ba8177000a034c05f86b500d61d5c3ea871707c21a445c085e106da419a002c03b16a20034007802300822e140298b8900ba00142558b8d172207c40fd8b7716e6006402c80831716167436a405980ba01045c28005171a07ec5b9843500d1006602e8041170a2e340fd8b7300762d44006800f02ee062c0b78515171500160208b8500b22dec02e800516e607e45c0800f00be39045be808d0eae32dc6bc400580c2014c5c4801900822e1402f802300b22dec17c803b16a20034007817506be02343ab8cb7197609ec1408b7d000a1784040913f1a8a03445c38b83062e065c5c8408d80c2014c5c48041170a00ec5a880570bd501860208b8500be00ec5a8802300b22dec232800f00c22e047208b7d011a17843c98cb70eae028c28a81871715028e482805c811b0174482806980a62e2400c8041170a01645bd802308ca00ec5a8851517162e342ce8e2302fe2e1c3f684b10362393a02ec053171200640208b8500be008c02c8b7b05f200ec5a88465001e01745be8069170600e402b8cf30eae01ec0058cb7170e09ec2538e4106c62e02034c041170a0fec02e8b7d0102) (ReplayFast.packedGroup 6 0x3eb4411803685b30dc40a842d781ee131a16ac73920dd044626881ab02210b36336884e85830b142e89098857f01bc15342bd858a094a15cc3db21b90ad61a38d1a855b174412940af842214dc86a400f899e06ac39a800f1bd2167c05742a58e2a0fec7268438854312bc36141c18cd203ea020c4d3008215140e0822f07f613e214fc71f1ef50a5e2e186f6851f315432d4283843e03ac179427984f22602140c7150e8616c413fc20301b509f66dd82ec84f7199c3348a2082d305a40894279823e2a5a13bcc810295046e5de82270b61046613b916b023604645154277929a247408f892c8397072c137cee904de0e4c4bb426f871a3ba2132d12b0e2a1d0c12cc20701b5095e5928215133109366dd82a6849730a4148831b2209090e109817a8483099c801423d9d7a08ee6d88e2884731a5c67542358dde1bd43ac42338de61bbc37a824f1f06452430a40ed81da15d2117c127026e00c2114c66f1fad060607a8180843f19ec7f2421d8cd60b82109c5791f85031e07b80c6841b1a14400420583362162001c0f7000507fe2c389fa83fb17248aa41c18a8a07020fdc7190c3107e633990fe83ef15ec6f041f58cea35da0f9c7151b1d07c631d8f7681d703ac23e41ef8e0241d20f6c347213907ae33f832683d319bc35f41db8206076a0adc15b0a59074e341875283a30d1480440e781ce373a0e4c9f114e507160258c8e8377050c0a3804d0e2106c63768f60835f085c48d4083a096020a0d6c6831b3506a62df8748833b054c5ec41978e2e06561ee874280f319b403c41938df637a20c5c54f190d06267d483b2830f1c5c808834307ae3eaa0c2c2211d7d0606252800682ff152428e417b977a13142d7417993f20e0c1c78a7c818f12940634177879a022c61e82e682db1c5c857415d8c7245620adc15b0a6614e455c415b927214ac49d41599efe418c55e41578592094a0aac67b0bb1054618c8290829f06ac1e0820f07a2074c3c383a4822311144018564821f19d40ad41098afa3b02083c4db1bdd03fe38986a90e7d03f61e283bb12c5017e02f909e81f71bec70a40ed8ade0712072cb6f08ce2db2071c70f17a50386203843681bf006c015814481bb1c4c3a140db9a7a1d0a06cc2b7006d034e0838fb6817316d4251851c816b160409c84fb0dea135c26c8c4d06b502ce32387b5074502c66d48271006502be1e086ce815b011404d40ab84e200ee39c803b0153385c1ad40a79f4e28f2052c66105e212a477240a394b60e0c50a408f8cee3c5a046c02f05960b4418b8f44810714d4422407b8cf20b1c1784079895e1aea03bc0e50e7501ae33f82651fe901a634b874080cf0ca48b34065a12a0d6a031c5db00c31bcc1ad405d88363cda02dd13d1b11015e02b8ceb0e061c14535870120322c2a02cc68505e5015e02b870115a61be402c870514a1016637f8743079e1b947e88ad515020eec0048e851385015e34387030e021c1437286e10df21a8c34b8b1b14e22c645858d831fa20f3c55083bb00b2209c39b88330f720e8c15880570e421af202bc701063e0c844ee867922f2015a02cc6650cda30e45784057871e28ca002c005176e2e9c16b8bb080ab2cbc5988fa080a718e488d405189a6455a020c5451bf100ee20b841f09ee424a01cc3cd0ce21f9a01bc667207100ce34185dc80471624805401982823fe4704401588a235fa009c26f02820d6a008c20f06422fbc5f8864317d1003e39986fb0acd00363428eaa80171bcc375837a80131a0c1339110800f0c7472b4005800a305416e8c02800b0b7c16d8bfc80070c4436583328003001c5b980130d16002c5bd800716e600ec5a8800916ee05e4000800501a602f4006800f00060a4c5bc8037082201945be875704921dc4008829b01fa053a001c01306be002c5bd800716e600ec5a8800916ee05e400080b3000a034c5bf80f905fa0bdc0018b9116fa2e1406c8c29072e187c2f0860d170e36fc77d88788027002c5bd800716e600ec5a8800916ee05e4000800501a60034007801316fe0bdc17d8b7d1702092403580110eae34cc5ba401380162dec000800716e600140098b7d0822095a009c0131702002c5bd800716e600ec5a8800916ee05e400280d3001a003c124801116ea09646784013800a03dc5c4800b16f6001c5b9803b16a200245bb8179000202cc05780d3061209645c880650eae0f8c78c4011875a396c71a81c70afe023a005c00900020034007830505fe2e045be800b16ea0eb40ac8e5a8017001c5b9800500762d440048b7702f2034c0714009800200140798b7f05f62e0417b8b7d05fa2e4417c8b7b016602bc0038b7300762d440018b8500121d5c7f688da8013001401d8b51000e2dcc06980148007000417d8b8105ee2df417e8b9105f22dec05980af000e2dcc00280d3017e02dc01d8b51001a183c619836b06e6419c0be8501114e236c3ab40018002001445a8593171100060038b7300762d440be8001000e2412000c00100122dec008800b16fe001c5b9800501a600ec5a88051193e00cc0018039006e33045c18b7906be0062008c00d001e01e403d807716fa2e1c5ba8249075a38d47c181c70cf215b439d400980762d440038b7302fa00040038b7300220fe400480048023001c5b9800501a600ec5a8807900ee02a45be8b75173a))) (q (q (ReplayFast.packedGroup 6 0xa5c55843818b160e021b2c80506c911265688aba816b153c05a436786ce0d7219cc33908870adc1d3443f849e0b4210ac21500ab022c02a43a7888a13440d583a70ad110f63508ee085c70b8c39f443b8b0213547098fbd226110d6192832b01a110c62d990bd01b50ee605e8c6682fb1d141018f4681470ee405140bf817e033411340e597e62fdc5fa40e381c605f40728b5908c611ac5ab442fa1721d0a1b8c37103c9086e85c8d8281d340ac068821b1a2203a20f3c1330b1208842a781e70b6e342c182442d85560aa40218d6a843b0874573442b87760f144db4429827e42c2212c2a90ffa0aaa1cbc0c1019603341038203072e109423f915281d316142d7409f81d2027a1d8c08b17410c4e5048a0b076225ba17cc31305f10c06189830085f70c4c17d42e986260ba2173c31305cd0b8e18982e285ef0c4c17b4041862601020e2c313038908be189822e83030c4c0c0442786263f8205ac313016902ae18980aa80cb0c4c03240b1862602c2029c31300a5034e18980d2884b0c4c768442386263d4a01dc3130075106e189912488230c4c45744038626332a038c31300e1001e189800687f30c4c85043f7862636a21fac31322d90fce189911e84470c4c11143f18626300210cc31304310fbe1898bae84eb0c4c13a412b862604aa1f4c31321290f96189902887c70c4c84943e18626308a1a4c31306910f661898dea84370c4c10d43d5862631321e0c31318a1034618980d080630c4c01843bf862630ba1dcc38f1df90ec610a85a2875f0f5c6c143ad87860f1c4b743ab8b9e41721d2c34307ae37ca1d0c3c314290e7e8988fcd0ae508f638a823c873736842b943978626033485e8ed0841738c4244820b1fcd0e0618980971c6212246d7876303c90dd61c48a4e842715e41ce817b0dda084a18ac2d322920c543a043698d0a025c178434b871e283a0fec28d03f90a5e82a8abc84870e3c50241bd8a3a061e10480da82eb107c75784fc808f02846038047021d05be85f80e9066500667808018828715f42288015228a15ca00cc73100322b9c1ba8fd10e4d006614b816f0b86061c1ba801909b62f747e28e23075615da00cc14300320dd41cb8fd10e861d147ba8c291f26395471c836882df050c00c85550e2a090a0a1c3131d4e170c33a8019030e0dd42bc8143035e3c241ec83731fa23f4c0de814b02de15240ba83970e8a1a9c35280d1044a40b214bc7130d460e5c3a34243872e1d0a0fbc31305ce443c01841bd8af20e743768def048506ee2bc86f10dd615bc329873e835f15e4339873a82df15e41c0811a8287061c2bc83750e760e5c6eb86510e8900660b787310286250c1cd8019191a0dd20b7c1870af643f20a1c313030e302426a857b003213f420f837517f2050c0b782c91fa600c20b7c31306ea061c60480190af62fe426a84fd083e0d241d041438032061c709855106ea1cc4573838f191a284209ec38f142100660fb870b1792061c1ba81bb09ea04f400c804b021e06ba09ec18703ee0e7c09e81bb0a860dd42bd83d90e16302426a81430dee05bc0de812d0aea06bc32c8397077106be39883ac82df08ac1ba873102de0e944a18acb035e2cec0a98a5703730f5c85b414386960cf40a1413d862607dc0c3870b181213541ba8731037204fc74a813d052e1bdc1a48455075b250c1cdc38d14210a5e2bd91168377061c1ba8f73030e15ec26a84f9009a0dd41cd81f7073e1c2c60483ad052e15d40de81bb074a447214bc3130af6135427c8c0907fa0d2414b43ad84561cc44a18acb15b606bc2988b40873f1c2c2bd854d073907de1ba839f03ee3f441d6873106c62b9a1d6c1870af61cec32783970e8907de0fb8186874b0c4c69441af835e2b6a1cdc3130af63f4c0fb87151812135427c8bdd009a0ff41cd439f82720e941cf43ab875e34921d2c18703ee0c4c0c38c09026e0dd422a822f06920b241d0c39707610e7e3988a11071e2b9a1cec3131d420b8c39f439b93c6388a1ccc313189d0e5e780837507ae0dd450f905f1df9061e3998f01030e2b621cac6a70e81061e3998375071e0e4c1c48a0b127a294419e8ce7030d0e0e339910286d33e042aa8b4f16922d145a58b3f0a1a0da452743818ab61c5471490bb1d790dd639a83750e2e1c2c5228389150d0dd639a837513fa3274543838921ee29121bbc57f21f90dd639a838f1e022a1a1b9c6a31d910dc660981e686d70c4c09d909686cf287c77e813106cb0d8c4a3838714b50d8e1c48393125d03960728b5486c313340c9435f84e21a0c75243298d0230e2191c32306b50c9e2bd8e0c84531a2411443238dea13f20efc09d03bd016604b8058863304fc858914c86270c4c18c8f0111be0e2445543198e2e3c0a189cf0111be0e3c45041a98b7a06a2187c1391c0d0c2e32d8661062e451a184c31504690c1e53f84af15090c162c484fe84c30f746c14021805a008464982611b110c0e2a481d6860301fc7c342ff88420bf63408f2085f71c742908f1f0dea0bda17ccc2f09f90bde51890ca85eb2f145e883e5179d003e1e0800e85d31bdc173c4e309c200c2071c70f01c62e542358bd685cb16ec344844a85c71d0c2d881810b5d052e4be814b0bb90b8633c85c31f690b7e037822501f10b761c78a1285b71c34651837a80eb081c1d58074806f) (ReplayFast.packedGroup 6 0x34c28d42938dea146a143c35706ba04ec1f4427d878a0eec4d540f387860f144ce4039871e266a00fc61f01e60d7c00f8487052603cc38f8039086e09f201cc48707ea007c1b282cf0c420dfc24380f307c62ad4079801f090e09ac30f8c9b084a1bcc143905b00710b3e00f848707ea006407986f915c2271422587370f720b3a13ec38b04f90b3e149826b048e3ca416743e384d60f8c1ec448781e6187c89044818e061c1453643e38682326a141c67f065a0904133828286cb260c3108984859f2a143108a828527008c52a862114b10a1e55f8621158501ce1c7838913e9007e00480f300461c7c0398365003d018e2398e12803f170400f861f04d6018c20f841707c60fa4233828704a6310c14982ce889301d43a1443784d6422a212c01f00c637fc1fccc9b079b105c19f846686cf119c1ac40738012008c0398389149901ce079826b00e603cc011871f06cd01ce079826b00e63b2c1fa801901e6187c8288f210e721a048268c81079a187c8288f210e72103c00f835d022a109407d43cd881e091c1ab835d0dea045402683ef020603f400c86f910aa03ec3f99071089100e657280190df20f3401c83f9088211142958add15ae369456641b3885e06cc06d43f9848e0d741fc848a85fb09ac17e44258a4e1c4c17144118e3e10161c48a5287f31cd43988aaa87eb0fd4572866b13910fd6333866f138d0de679a8a3686271b9c2734293819e39c20fec38f134907161c789ee831715e407640f38046028e38f80a2814310cc1f44023803e187c38b80a10046170c33a81f5202e107c1f086f720020efa011d0f7124e43dc05081c50e2e1c7c37c801f0c3e03cc0fe826704da09741df8023202e171420b86650e721bdc641818b17f20d0c293854f1f1a0644256838f051a27fc506837910a201d42b888130625008e136825d077e1c5c25383e1045e125c01141fd814207141fc90f70e3e12b4079c717003e187c33d90c101e60a4c80b900107c212341df822f0047057c37b837d022617541ee83d7064e008c0e140a18c3e02840fe84831ed609ac25640a1a1ee02821bfc62113910a5639a8731137509f64a0894481430284493415584fa0aba050c155052602842564293832e1c5c00f861f087a363c25e80d0839710548bf415581421c7c0e2855502aa12b20cac70115f90606195806f055d055638b801f0c3e3664079826d02aa0fdc0af8465216e0a4c14a8e1f030206920aac0f304da19ec6cc869f0c3e400438b801f1e260dfc243841102aa06540e5437f868e0dfa0e5c69f003e187c111842720ad0556149829506de387c67081a481e719ec6cc869f087a1c5c00f861f02aa1a6c37980d101c30f7444640a1a1ee170438b80a1038a038414690190d52187c765871f03a2156c2eb917f0e7205ea070d0190d561aa400f80a1032e034430f8717051a3bfc2e0822500de10940f68089094e20c41fd85d70e7216ca050c61f0e2e0a340e281d10e3e1c5c30f85c10bae4064355800907ea37547f7873922fe07140798f3d0ab209b4354828d1dfe038421b83471f7210147e7871f07ba42e4813822b0142072a202c5c10c3e45fc0e290190d521c5c1468eff01c21bd42eb8fc90e7215ba079c3f520321aa4355861f0e2e0a3477f85c1038a1c7c00f81ed094e10142aa8fcf07ba356c068806f011203cc0d243f58c3e1c5c14681c503a2414217fd1051a4a1a9422b42a5820a051213dc27b142107462e08eff07f6404a0e2c1d10e2e0a940e283f483a31c5c15281c5003e187c33d826103e610f48608427202e03441f08e1f1d8a03c424c85d5055d0716269801f0c3e17040e8909103890a9615282ff07eb0e3c87b84b4854b0bfc38f861f0cf6098424083f5093237ec1528eb6898709840f9843d0d3603421fac01f0c3e07cc1fa84bd884e12fc70f417f82ce05fa248c4df09210f6634083d88933007c30f826103e63c4c7f884270b8a0fdc8518f94887b0f6c21e41c5893241440e2828d03f5126620b8498896f10648bf42ff8b82424400f861f051a07ec253905105fe010c15544b594261884507406384d6018a0c5c18b004512ce38e801f0c3e170c33a8f6b03ea12548ac9001094e100c20883ff06860c2a258c3fb05f512b616e86210695129e136825d0061128e1df849689431a0c86f4063803e187c2ed8063093f17142e38466893b0e3c51f4461882a11821fcc5c10e36007c30f9051083e105c80a83f8838b007c30f85d70e72071224dc36f034512662e0841f07f1124e1c78492892f08bc7ad44958b864242249c39312550dfe0af837f052a04140d144918e3a433a247c4f10e75121e00f861f090d123600f861f07ee1044789448b822a03ea243c03107ee105478943d9803e187c2ef841507b101462a2805087970f2c08f819289071a5c6cc44818c3e19f4033801f04c207cc21380d1097a1b6a23fc5e30e9d11f61c78a2c88f7134c292447389aa15ec081c0ed020615d2238c4d50ded0fe61df83f882c7058c1bc446f8dea0dbc292446b89c2138c22c84470ae5119e0a0846681fb0f1c07e412f843204bc0cf41c5838a13f2234c38f1475001e112800682ef19c40bb4467825a00c21cec579073911961a390c8847f0f5c11f44638d561aa4068446187c20bda22fc3c313d111361e190348897260c1e689c4852f)) (q (ReplayFast.packedGroup 6 0x3c1c27a8012826f3c1c13882ce824f410c7118bdc81630fdc1f08ec48147065c38b85791fa21cfc1cd84a908b20e7c01681be800b0e240028a56807300141b1843713ed001605880a3000a00e41b18127014600e41b185030009049e2a487151b060e740b283c11c222402058c03906c61404002c0a3026e1cc41c48363003e1be405884cf024e1124187818b104e211441980051499062e1b180a3026e12e401c41278146133c058813700721cc41c48363003e1be413880651e0e0d741ab8247081e41346408115026a1bd423783ef031607040938851108a1fdc563907114990706197809b03d502c605880a2826f00e41b181ff0145049e333848c81530c6c3a040058a560014114405d8f6e3cac6fa8127026e0fda01cc1c107120d8c38f803900ba294c0e28363038200e4032838904fa1cc400f830f108a02a4380800514e90c3e33589b31112014a054c6810e62020c422840f0dc6064c08a826b015107161b181c1007201941c4827d00ba1cc400f89af061a19ac2568844807307041c48731003e1c7c0e280a709fe3ecc187833d084a19ac01c4425908a020c380840f00e61704317917e867b1c7c398833d001205e4039866720190c3e1c4845e838b07041c4873106c6007c38f8051061e029c0e287030a5e2114335866702f20cf401c430f8832161c1878301026636bc2448bf9064e408a0e0c3890e3e142452981c0861b1c7c52941c18712109405181c1061a1cc400f88450e020e240028a5483830e24284842501461cc41388f0706ba103c08a850b14c6070452e450b9e0e103c5ea873107120d8c28586670cd2014c52f450b803e211404184ad800a2992212c38906c6109413ec27d0892379c237427da2fa09f2212c5090712007c180850b084a27ac00484ad00e620d44218ec6884b0f0c212450b878627ca284c3631d52028a267c005050d12b638f833d001205e42568072861f112418784ce84fb1f1413e405d8f6e04e402e45078af216c2274c4db1d5902c621b836280cb2f541388065026a0494058841509d10196138868506b6019437990468157045409a8125015613b2032c27117aa0d6c03286f31c49141674b8f35022a103c054433d8012099c19681d30c723da20b2c7150a3e05947d480db067a39ba281c27106ae091c10445018a92161439544ff8e3e029c29a8fb289f70c0442244f78de60d0419f85dd082a107401843098dde4524184874089e328242958a0680d719ec31c806b21850c1e5458a8f13720c1c61644b984d6014c2458017005212e4210405380a609ac37990d68157103c058401381562f5413880131c162fe420f83e880bb01741ac44e987d20d5a271c55f0a35138620b83e8801b12241f7800c865f19fc05e832f046a0bba26bc3e91c4d133e1e383c312d5120620f84171d6a1202264c667108912f620d80c5071512b63448078893f098c24cc67f065a10b2246c66914bd08a65378a6d045226c2186c66b0cd226b2100c30d0521077e135848a82e705cc71c912f017608040ef448b8c72413a237c3c7077625e2224c3c7078a2582216c2ef05e630a4899442b9bea1edc24f8f2a80273ad405880330de6004a214c6ef08dd106e38a82e281831bbc06042418d060902208c7151c990ea63988a10839717140e5430987520c221f2c7311bc5020e29a8082814b029432e43998e3a106a1cbc33b0b490bf633c8f4085eb01cc3b340ab97aa02aa058cbd501610b3e6ff804d1ad9001600280090f8a10aa06ac13f0852453413580d4852b18bc828428b827e10a461a40d581aa0f92132c62f05f908262a48d8319de082488a42278d0a02448b240058012001204ac68504c6381c713833f044e35b404a823385e60734178422786d201640e6c32505a505c62398459019a05347ab40c18dea11248984005803e18bc2e0826b20b23c84207868121ee001421b9127048e444c1ae8c07052a436c01483fb0c5e3bfc1458fa50d0e045479087390cca3f5400f80c10d0e045400f86a9093205c4293819b055e0c7c37c883b106e12f20b8c1cd01a201bc1128d6281831be441d841101f61d5442284bd0e0a12b435e40058e2618bc1358f2121ee1a043328fd50b82416400f871f1936091c1ae833f068208cc245804d085a0a2c002814521b600a41fd80c102b60e62060c2cf0abe360c1cb83de800b3c843328fd5003e105c1328005006202dc19940059d6a105c20f8171006201f405b80c11202035400282271112218c17a889084cb170400f8417083e035c0c6826507d20fb429d848c86cf17341b344998a92360c07f8cef09320a0225ec6f910aa21143f986e30e0a13a453341ff827242c47ad405d8dea07fc02e44b581aa09d42098318895b0c844d744998176042c18143d588ce0f541ae429388660a4a246c8450e0a198a02ec33f08ce01741f443998732211213fc27f0e8500ae1f4802a89171cd4398838914910bd60a982f487e710ec1f642958e6a1cc414a8b3512fe022c54643998e061c141c9893086031f14079402b87e600ac1cc41e583ca41f41804487805a1162240c3e9073109a61348e5e8897103c07d442593e614d44f643e3961a139a1c5cd831bb233aa1bfc3c312e10d96104874280d7024c035435f878625b2143c701090101d603a8207029a0d6213ac275050d0b3e149835b0276) (ReplayFast.packedGroup 6 0xce4897815302b608d2008c26b03e201c42c08e210022018486b90c1025a238c1fb4011a1ee16040f880ed00e2004408a812d0282053c1fb8c9b0dea1bbc1e683e904fe1092008c58104d607c4038835b17f20c8c37a86ef08ba11bc21f827f002103b66ff80ed05c90dae17f83fd1a4903b664d8341067e1bd407681f119360cec19f807106d604540a783f886d7326c19f86ef1c0e0dac1ca82fe870709fc21842e5828a0f8a0fcd1010a1607e2008c0b701860ccc00841538df6054c4a64291846a13fc2678c97078a13b44ea89e50fea11147be4235a04a064c4278b01160e2bb4582882120a5054e37d8b01160e054c57684451679019e196867f08f20e0c033823482a325744a5895912a225544ab895b09a2163417240a985220544054446b8a0226d20a6c447226216cc0a686c50a21015622f822b070e083c02a44478af202fc235839f0ade121c22341f98dd607e210ac9231296247410a8956870f0e1c4bd433996522bec53e8b1713ce26645908339155d11d61e8848888ab1cd43988aac818b310c65187408023030c062888510e2227448989150d5a0042229c55b042503361c58d83019a33ba216c6970dae11d432d43c7878e0eec4c043f9867a145487143e3a1b60cf21cac41706790bb6176895c86d70b2c62d839484a70cf412990db209a0ff4286414f910a21c446488b7029e241a0f2c9bf124626d44b4814f13bd006e00e801b0d4e1a9416584570cc105ee338866f15f501c60bd8de504c6001433c911100e1003619282c503ca04ec1b58f45089e00346d741e58b16079479c429788aa0f8a0e7c4530d4a196a038c17b1bca001433c886d067a01c420a841d09ad01c60bd82631bca00147b5861f0b8619e419e8499081e30344368517009a091c1ab83f90dea0cd4377833f0682092c18783ef05620b0c6f886870d4a0a5c21b8071049a0c7c21a83e303221c7c14381d7039d0f8e3a180750aed075e29381d71f01073e3a183cf0e4a210442387b10fe21d5405583e3039e1af41d18a88849b098c12684a0852f05ec6f28005067a098c28b8357067e01341a083ef1be21a9434386ef0dea19e443683f9022a3dac30f85c30932103c606871f085a08c418f84351a7e192c27182870e4a210442387f10eaa42041f184ed052e1b0228bce0702f50f8e1f1906c82f743dc0028ea7067a05ec20a8275000a3a9c19e817b082a10740158005067a05ec20e826b085608c20bdc26b048e05ea28ac41708cd144e237902e8a23081c3a244e599ee1392240c6f50dde0c2c1fe80c108ae033406d40d3809a170c753904d1902034c1ea41ff8b8619d4753827506ae0ff41ff86ef061505ee1358005067a3a9c24081fe823705ec066811a83ff09ac002833d209a32040ff835b009a0c3c1f7850d85961a9c6f841ff800a09ac19e904d1902170c37a86ef03fe0f52111c1970445073617381cc8a17316c676450988ae1d140668f468a0700bc01544e98e2e0f6c672439d98ca0a9a1c9c39310890d96693836487271c043818393129d0d962c58087073908f638a84e906ca036a10bc7330e6a0e2452341d98af608f20ddc14d03b242f48724143837637bc0a18fe8841f085c10789928a030e1c49144ff878a2762270cab7088a2b6225cc6fb0971094e2e18253061d133e1e289e089730f1462344ad960e276454b8f2914d112667118d410cb505961e28164891b18e4861406184d6018486b44899772306a100c63920021a6c65c820088df107c2704407a1763d5a200c26b0c5e3daa1b8c38714c1032620380c920cd027604e8370838f161487e409d813a02ec0e342cf870e29ea0b2c3bb137d00b6319802c818f2c1c0b28a96810f021c5da402d84c645f424c400d805e00b420082cf04c600340638058873b09d4046c5cf011a0e72188c3110665103653490e714950bc6315890683bb077417841a580de08940d241cd88aa103204dc26904c6019434184491c4e0cfc37786f5039a026a224d17b05dd0806157820105550b3e33b8d7f059e196a1eac10f0cea0fbc18540ed981203b41ea42ed870e29f2065c0cb01761122038c0eb217a01c4176445f88be2622212c5b3184a1092149c6ef0525117e5488a61029e2bca22cc6f30dea0f3418d423b847614541b3840c807f00fc69780ef017a0bb2076c02d0af611540764449866645ba0c9cb0f03251096748840c87cb1c546be43c18e661cd4552411193162c0454b8aed02222bfa1cec44f1afd02be4cc8b0916422abc4ae80af164900fe6698cb9007e0d72176c2ed05e619e43ac40d78866035a0c8c1910a4907ae86d829481af07ac06b8341067e0f520c8c1910a35017e0ff805e80b7324c02d833b1d8a04b41fb439b8cd621121b3cfbb005a11720ccccfd033106762608947159e296c0ce836395d22adc2578ade86b3251449b84af127d0cf6135810e865f31cc72a8df0863713e439c85dc862f1604710430f821e0fbc69242cf862e0b2a0ccc19906b90a9602682a484fb3954206427195822b9a04dc68301350516016801d028908c66b6835c84533c3c4ed42118d021054782409b86ba04d4123806509420bbc04d80bd0eb107fe026804f06b907ae37985cb06cd054e57f815314d10716896874283830adc1f2418b92a22c44108898e82cb0adc4ec404b86ae0d6402582308027)))) (q (q (q (ReplayFast.packedGroup 6 0x166008802d0b1640ac135868109ee0d6a006c02d0022349c1b2858b010e098c8be8227012e016400683688077004425a802d802200ec33e802d04c6389c23c832d041a1bbc379833f062a10b417940538e2e0382016d0f7002200ec0338715005a0184032812500e209ac029863907b201f448088b7113a11d4464406780ca0184092803b0022019c03a85551f02014c03f807104d6014c31c83d9010224045f288c880c3018401d406580ca00ea03ac03b1ae20042033c03b1bba0042032c0110cfa09ac8628200807700ec008806504c600442158136807743dc01d400f910a23f44648907001e242a02dc5830a9212f4753841a80770044038826b1936084401d8a87016e030c48088b7113a0ccc1e883b480271524009405589ca1772026ca97153a38b4553403f8782215439b87f30f7212b458784ea807b115433786fb109e20841b08b13153a036458a403b8d021bcc1f4841d0bb900b688080c48027160c1404011a0be004c008802d1bca098c7138e0722fa1bd4377833f007e0c2405482a703ba0bac192874307be39141039152805b07c487b826b005a00441ab86f321ae00f40388dd3067e1bbc1ae81290276045484581650026192c2af80b3024e177439c80a900b6086c0cc803a807b0d5c37990d700e200448458dd30ab20d7409d81731e7a0672016d0f704d600441ab85850dde0d7409d812903660cfc054827f0075004e0098715002200b41318e2722fa19e443681f10022374c01e80130dea0cf402f84e2805b00b4008403b8e7600ec0f1402d84d607fc19e40138022004c32f8275005e07e46f28e27005a019a009c03d0026004403881f104d643dc21b8f3d0aba0d74897819c807b071c008403b807a38cc153401381aa004682f80110e2a00ec00981d91c4e1bcc37a8e07026e3c1c341804d00e9004e02a803b0022004c03ac09b026d004e70381151c4e098c6f28071190a449c0a7801308b1015601d8011015619e471386f30dea381c38a833d026e013624c81908077004438a803b03e608e402684db0e8601d47408fc91cca102c29290a9030d0136008803b00e208e431b81e50e2a09ac03081df0cf618e486b804d20021bcc28a8d92807707c487b803b00aa00446ff80c11d1208f4064855e818337fc135807100aa03044e8803b098200440f280c7026a04941fb80c9005600bc82e805b031e4452064c13504d6066c281805a818f456c08a80fd0456157c325814521c6032422e820f01ca117a02dc7150196036a01dc071018200440ec81e500b60154260801103b203044e8807103ca134c135803b025a05041fb85131f8a0c6c1f484f30272456c08a80fd0e2a0d9c064845f0476038c10280bb01b500ee01d835b08de13f2060c01101821c54135833d01a60d72060c0110157170c19e8ea70a250156008818d00aa03341c58411015501560088055031a0cec1d583e5087202ae0bf8f95072d01560088d8319de081c6d5871504fe33ac0c68431217a1ce418185c304d6006c118401183e202ac008809b00aa37fc0088139026a09ac33d848c80ab43dc02a8071015603f40088dff027204d408a8f8104d6444c05983570de6416430f8ae92036115407640b3a03611542078d93081a03ec19a8b07160a2a5c0638b090b761a241e880b280ab43dc03880ab203603f40088dff027211540928135022a01540f2833907ee43ec06090590c3e03b2060d01b01fa11542078d9305220cd413880c10b761a2408886fb161e3e7a060c14d155102ae0a88e270dde44040f880ab002237fc09c807102a219e4713833f024a04d443680311bca098c2248c2905621bbc37a81151f020cf47b5824d081e0fbc30f831f1be20a5c34383c7156e01c40dd83c1039a19b44198193081a1ec484140ab82a219e439d8e27018200446ff813900e21bcc19f8125026a21b401881cf1bca098c2248c2905621bbc19a833d1ed609341f7861f063e0cac21a8df102161a1c0eb8743079e0f1c0558ab7106607366ce81bb964229f45578b090a0a1ecc61540ab82721ec43f883a301562a5a0a8d0f7002237fc0928139026a09ac2e1833d07c641341ff824b07aa1bbc12940558af206ec2b886ed00a905364ca8b13163a2bd422189e081db2b8c4e58ac515ce1a2425c40af839a00c2008d0f703e237fc0768071015e004479e855902a2127c80d814c82a3156479e807115f204dc0a6c22b022a03f48ad80c908d60e1c1b8820f076100466ff8011015e03b426a8171025a05042bd8473005e0fbc81940c984560852057cdff002203b422385070ab615e426a8f570376053471540558af20e0a008c1f102a2045402a871701da379419d82db002201c4064826b072a156479e901b01fa0fb40578193046a031c5a340c980e203b402a8de503ca054438b833b025a05040b682850192119c1df840919ee32c20f2c913110a232444e88f11132241a0a8cc9300ab00440768dff02a2155c79e811500e209ac09b80fd05ca456c80d81e509160154207894d21d224d20a8cdff002203b40f88071022a053c0a0812d04d60fdc2ae90d708b2054457c8e27078e456c02a81e4802309ac0088137064601841cad0e309150c8e07680111bfe43dc172429181fa0fb414881930dbe2c1c5808aff15da2a5c4c580c7074d0b960a2845d022a03f403881f115f2) (ReplayFast.packedGroup 6 0x43c02d836b058601e40ad810f06d60b0c02d852700e2010c01f90bd07be069c01e8ca0807f3e040ad852703ae16d4112803f02f901c67c0810f0a4e19d42e18ea70842073c03882f301d6039c2da407182b60cac21a84c503ad00b6002810f000e00b402dc2fd009201ea016c00506e600142e1805b00be043c826800d19020d3401680050b86001c0ae800500be00341af805b0e3e01cc2aa84c100e1016e0038005021e0dac163800506e6003402d40798d2e019c1fe8df080bf001c002810f0b8609cc17e805f0a4e01e411e843b184d01e62938417000a170c13986751d4e0bfc1b982c3058a126403383bf006201e4613871520f23f1203cc581092e046a02fc00506e6007c0068005021e103c606800700be01cc2e1827305fa076403c40738cea377a02fc00506e6017a033c6970a1237c202fc00d000e00142e1827305fa016e1af871f181a01cc0bc89eb042e07ba003c0051ed618bc0028f6b0c72001a009c05f15dd001e00980070dde1bd40068005021e103c33a85c31d4e1c7c02d8415083a0d241858c3908a2101404b405b8026001c37786f5000a19d408785c3001a1c7c24c805b124a3ecc842852b1f5e0dd202dc013001a3e34002810f081e1c7c03981791f6627ac7d681ef10821b9c7074013800a001c37a86ef0b8619d4087841f1d4e105c1a4830b08821c7c6fa840f001a007c009805b03b20a1c6138725108205e44f580a70fc611b202dc6f50dde170c33a830b05fe115c0679146800f019c006871f011e001c4928fb3210a016c2958374800f023c0338527000a043c753800d0e3e24947d9852b04ee42141ba871519d6360c1f28d93000e010c0d3408f80ce00142e1902f184e021e33a8e2a80cf019c002810f081e19d42e1800d010e026c4928097012a11440478015090a1a9461482d7057e131a04dc08700ce0034002810f081e170c00f809b00f30a1c03c409b9f8a136c04b408780ce0014087840f001a021c0a180978e3e01cc0bc8fb303923ccc7d640958cea043c2e1809902de11dc1538c291a49021e043800d000a019c08789eb04263e34207871f02f23ecc83281c8810f00140878067081e003400f89eb0e3e05e404385491249021e3368f8d0e3e1be4143872510821fc47d980818626209a03fc0250cde3c3c4e7405f804a19c4114401b8cea043c2e1904d1902017c353801b05960c3a03cc7251082211c3f18755000a1c7c053817913d601d6236807908820cc2033c00d000a043c2e18df51f1a19d438f8e2b0982019c038c073014e05e44f584af169a07ba033c0050cea123a032cdf11c360bca030c449015a02f4169401f8c3e3dac00f405fa20a37c416580cf1dc5008601089b90cda26f202cc2c50149015633a85c300a90136381819480970fdc174403f9d4e00aa01ec4a50e8900be2e4861c80571a9c35280d0804b0094575867113ad0096337866d13990086338866f151d007638a84db19d61d0c18e86ad082212a48b140138de619d4240810e802305ec4ea866d13cd003e338866f129100361358247001a18b487b800d00221c6400e800f09b63a246ff8135024a06440508422801f007421b800d001200340098ecb003a37fc09c811500e200fc57b802111fa1bec0074021801a004400e8dff026a1c6401086f507d210cc0c84021801a04d400884dd0055004e00e8dff026a0044006807119d6082400986a31c4e13740f2802a803b004400e8021047a157c744800d0e32035c203847a803b003400480710022003400e802f007a0bc413a802509b900f60178dff028a0034135826503d500be0388dff022a04fc0a78060803b37fc0088d83031a33bc10180bb040e09ac00e40258abe0a4a010cd831b56081c677401d801a444413282951d72438a008c00d0c5a43dc0068009004a10dc038800d004a00f4008857f010e09d42e58ecb06e62bdc22a8165003a1c4c01782e900423cf48358dff022a0d54006844b052900960068009004a00340088dff024a04d464d86f5067e0d5488882950e720fbc0814025801a3b2c038803d004241ac37d846b04563cf42ac83c705da00fc337845500b221543f98dff022a037c026836105a20adc0c58bec804300446048060802343dc0088437001a0024010803f001a099402f4021802204e47038065096a339c18c858904d20d0404e8c8a80230034033801106760a347f1816d004a00840254011801a01c4008800902c90046038803d001a3b2c1768067007e0164333906b0df60f04751801080cf00f4032855d0515019601f800d00e2002413281e500c100fe200800c807b43dc01e8265001900f60068009001a03fc389807102ca0dcc80d803d08b601941358437052a03541ae81c5081e04540a9803e807b03fc389803c80cb01c4006837303ca019405a805f80e2079480d8165001a1c4c1358c9b052a103c02f835d1f4a0454343803f0df61b740888b0680cb01c4006837303ca1c4c13585c1052a01841528dfe80c300341358c9b08de0a5202cc2cf12b500f62bc839f04b2037201dc54d192100360f8800c805b136c7e240119e7a21440c987fb14d2253457f8b030a1e2c02006d05f21ee00440168c4900760034066403b807600b4008800d007a45f404a403da1ee00b402c8131022a01c40b2800d0022312401d832902b20bb4235803d20d5)) (q (ReplayFast.packedGroup 6 0x1a9c352802b030a07dc03780f7025e0b641534061892602f402c4055801a170c33a8c810932249c003800506861c5c11f83d701760152005c0330b8a1a0c81f83d7076e0fc4049800b05e5017e1ed82892119005e00b821921a5012e26c871708e20dec85c8c8a807336647e790e507b636da013c02700fa08ca012c343036a048c0af8c310225008634180330b8e0fdc0498232803b1c5c2e1801b1f9e114c26d8d5b0141004e753810f082e107c1f085c31db2007404b400f804a01fc0094007801a249c0078005001a007c38f804b00be001c0398d4d00f200841af8037005a211201bc38f13fd008638b834307ae0edc1be80390311001e025805f001a003c002801f0df23a9c08785c30102107c20b8079005a0f8439288410f621c5c23886f706d613bc1df82b104920b2401b837b06be001c1e7882700423544038405f8096003c006854f00ce018403183f306be01cc37c883b104a0e3c5088a1300be2812033c087001d012e0078005001a007c6a68079009600b4030835f00ce3ffc034828303fa2112033c061001e0014753810f083e105c1f0807b087a019a03dc5c300f501867e88004805b0e3c016404b8566003a01cc34309aa3f04238901f0096171420f8038808b011403040819d4e043c24a80b080731c44193822f0ab900de14282bc803b0a140ab400f800a003400f8039003a003c01e807300f200dc1af80c4806f01cc03c8fef056203144b9837f006e0352007c283001d007600e800d0102013200ec00d00720014007828300e60ebc1af801f003a030a040c039001e001400680b7124d01ce1c7827a80b31be404088410e4a1b848254039801a00e401e800d22e6003401c8079001e02fc606835f021e103c00f80578df21c9442087f101023c3c1c78a2f0cda286201cc71f001a00140078683017e3034087840f003e033c02b80390926032c1c780731d8e289a02bc005001e00342938059009900e61af840f00721be47ef808110821c94370808300ad02063f88080807300e43fb88491d8e0e3c51f866d1439033e24a80d300e900e624a840f0b861c7c27384cb093241fc0df80cf071e00e2067cdab00e902fe02d810e816f1a0c05380330bb2413413b80b7008e36ec11940598d063a9c08785c300b6125406580d300b2126405f81971b0610d428e82f306da033a05fc0bf0b6a129414740d587863e3a03ac5c300e9034e6d28dab09b6388c83f81be819f00cc02482f6819b059c26d84991c05032e2e1810f0d0612640bf400f801e03260068926818f18e4261403f844633aa007c00f001a3e34002801f0152274401f804d0186007403c80c5908a1cc409e40c380d2028e4228701069500767e8801c807f3e3405180b500d201e401e803e816b0e2c208817e8153001438b81971b1e19ec24686390152005c21340798e061c0423e4069871e40da026c71f211d011e0b385490345003e38f80b5001a013460685c3021e19d47c68005003e1264325855f001e011c1eb801b17ba00641c94047801a3e3405a804d0e3e3034007855f0c96130433a810f0b8612640a3822b008e001400f806907262d045998b4303062ce2007c71f0abe192c260814700e20e441ac800f00f101a638b80470b86043c7538f6b17ba006c1a186f71b261d1c0219089053603e4700816b0055013605a8005001a1c7c034804c8183170c75382cb05d20daa034c10f07ae0f6c2e18675093209dc8268c8100360b2c330830f00861cec2b58d5b210e068a026c71f016a001438b8069021e103c02385c31ed619d40068f8d093209dc8268c8101763e042aa804d01821bd41ea8043034e126c1dc839c8183103c0028717009a413400684e906f60b2c14d8ba5133d0136002800d003e0d0c37b84cb003202f44228e75009902f61c78070817742342148df2816b001405a83d70cea377c00d40b797f6152414e9150816b3f3c00240b38b760702058c41f082e02c2031c0631c261c441fe8170801717742ef829b001502b60d382bb033d02ae3178c0a81530abc86180430bbd029e0b3854918dd02862bc8ebc813b0d0c761408f853a068a03dc71708e101e608e8bc280eb126426d8eb6807301ec047400580ea00e40024075800a028403c810f081e19d404e800d003e1c7c606830d13d6029c0bc911100ea3b1c17a4079800a01e4050c6751b3501e600f800d013a0014606838500f2043c20787050e4a0ddc039409d800a00e40e380048137211c3aa88410fe20c1c03a8a931e1e2a62039c8410fe228940398075011d025e2c4841f082e04ac01884f5036a078203fc66d00fd025654a8f0f1535023e1bc8a2880eb211c3aa88410fc601d203dc66d00e501c603889a70ce2288203cc00d053d01ce50b8f35143501c6336866f1341017e5059053141d00fe4e88844805b40ec50640139e1e004a003c4c10e661cd45a6901d153d00160168007000a017c01f81070a4e001433a85c3021e444424c84151c4a3a9c0068059006224940b0851c807f0014087802d083200fc02fc0050cea170c087802d222230340038e250832103c753800d012e005600a82c505ce37ba01fc00d007b0e3c278402d805a149c02f8005021e001c02d871f007a08f47c081af042500f6002810f000e016c02f800d04ee00b429386750b861c7c1b98499007a1c540de8d82807b) (ReplayFast.packedGroup 6 0x9c002826d005600b41108025051a18bc80c85c11f8e11940e88463085e01bc2eb91531c660222012c001003600ac01681e7007a008c03c802501e60064422402d8056000400d8027000e09b412e802d017a00f47c68023071e00644228703141100b62c0854f09460efc20b84f88057249c00040278652006a005c3470095000600080270c5e01cc00540278002006c87a8011004e40c2009c0a7092200ac0b385490296011c036803105f60fec2ee82a30bad000600d800100231c5c0cb8d8f087a034421384bf043d0006016801b21ea004438d828d0c5e406400585c11dfe09b412e84ab03da00c40e583fb0bae1ce40cb8463000208940378089000616ca000c2b9032e0164000855b0025004687a8a1521ea2ba4019802d003643d47c4904500221614695802515c643d400c8ab7059a208401d4025844216140cb834307ae3d541d980250cea01da01dc9cb150e036487e8ae6802300b400d90f51f124114562832900222b8c56784cd0e0e272c1908019156e261c42a8177023e1fcc12a834f09d6311420785bb021e2b9a019d0f5206100061e9807104de051c08c8000805b006c2c08717005a153c171402d803600ec818402b8b020102000c08b0002026404f8fdb055d006e015801b071e2832015c01b004643d4015843d005a07cc1308ecb084e0344027821f06020064818899f069604f407a80f10e0219ac8029128805b00ac241830100363b2c03c8023003200b44cf839b027900ae00d8033005643d41a5870105ba267c3379031089a006401188451a9a0132019c7170036008c37c80331f8e0a3431785c106e600dc80983f505ba072c12184af00fd00ce00d80790046006416e802d089a41044cf401ba1ea2b7c87a8a150dfa006c87a89cb00323b2c1e48ae309062b9c33585bb107620940198f55150d00ce33586fd066e0adc1288f6f0c8d006e87a8a1521ea006c37e89cb15d219bc1e4802b15c640c401483a5150e0c840198ae70d1202ca019cae9139619bc00c84b3092a01f4030402ba1ea0204818401ba1ea285437e90f513962ba400c866f079240c4190873700361e9c5718fc700160dcc54382550439006e57489cb06420f24337801911ba238456786fd00363e04562836100560d4c543900f187d006e00c8ae913961bf400d8a871eaa19d401983631f621a1c0f4401b93960f2437e801915d219bc41d8825109e2b3c3838321066e036457386750066006c1b18ad91c3a07a4268847e80571334294870706420f2439a802b00d20d8473a88330242045c0d484af0542178c0f4404f8cf618e480085c3009e19ec31c9001181a125434c840303e901ce136828d03f60f8486684a6803715ec26a87170cea170c00d807308e205d4197834706860f8405783fd061500d608f8e970f1600d2028cb0904ae26647c58e970ff21fc43c78811006a168c55783a5162d00ce2e180330c5e12da019c0510b8610642c3805d207e09b41df82f9006608ba040c62f00160a34136839880ff3f1c80c80f322bd01f60468031094e1074087407b8e661cd41d48a391406170c04e404f8686175c2ec804f05ed01d620a841d07c10166146800d00b239240a482aa80c70d140314073868a0a14122824f055901c6491838d135101661a3810100b1009e01380b480d713341b083cb022a082c4ca4069899a0d441b0406787862902031c25b058101861b18e1c80b30a347f14057803e02d202ac71d021215f4714828d1f8e119401781be80530d14014404b89be05a2022c4bb01220cac16f40438e3a15240b38c370a3d00ce2098f45089e09f2017c3dd02c500ae39a83bd104d00a61428a76804f059c2a481a5003d00860228232803f065c38b802b0e7d006e38b86a3051a00ba00bc0f10989004e2c280e8801f3a6c0fb4007800e0024002c007000a002e7ea862f01560a3480c82ab01de0c42003c007001606b4064800b000e003400f8c89026601e4007810f064e0c140fe80690a4e13ea007c00b000e3224006800f03ce00b2007c00d0016001c6448079003e003c0fe83010f8a00dc422400f8016001c00280130b1204cc5fc841f1d4e0f842e1871709d21bdc02582850181002e0068927002e002c0078007000a003401e801b0099002e0068927001e043c003800500521a0c01985df0de61bac2e384e900160b4c013802105de0a6c2324029801e043c006801f03fa0c043e28037014500762bf8ec0803708840b380a70a92069405c85dd098a0b5200bc48b001f0034493800f000e0014006803d003a0132007c00d124e4134003800f0d06103c002800d003e005c0358fd10466024c21083ff07f638140144017801e103c0038005001a007c38f8ed90906006c00b80299f7e01e402b9172802f1a0c2e184991db2320403a80a5058602ec85c801708420ffc702401787ca005a00dc0071c5e003e006800f03fa103c0038005003e02a400d83010f8a013401b88450e0201641c78a268037006c01e8927003b088400e401b9eaa03cc01b81fd081e0184110801b003b41342a481672252068402190db005212c200dc0791089003e00e800d181a015407985c30cea103c002801f009a003c03080cd0035003e02680f300f21c9442087f1001e211439a809b01290076003858500aa3a9c002871f190241342418717032e006c00e873f1f9e))) (q (q (ReplayFast.packedGroup 5 0x548558010802b1cd403d8279166d00467c48e1d07d6390a005cc4b0a962b7c1338029001e059c341800b0bba177c87c829b05120bbc1d282d28017152c7d18029001e35342078075082a107401884910a4e0e9402a805308aa070c0058115002200543338a4300a22c8200acb071422265c58f80351559004607d8ac4801f170c1708e2508c1000e001800102ba171c120867f065a099c17980490b8a00c460686390552074c7c182370371000e00082670006003c61d8006801f00cc001855315d2003c01980030aa6005400086830012099c00c8ae3159e154c57c8f891fa21154002884f1042004429382710426138475940118e0e0044207801a8033000c61d8000801f000401980030aa600540078019159d003e17085c304ce149c38b800f003e084c640832b00de0694272836f054d0066000803300060b842078015004a00042a98017003219b455b401980323e6c5624025808a007a00bd073000900560008317000500161dd83c31405000e87a800500063b3c58b4003802a008c00290f5000615547c08001001200cc00b813d00f21cc43338725108a211c3aa847d0d120f9c35e401784ce003c0034015800a43d4567400f8e2e099c03185c305c23dac7128075082a005437b803118e2043404781b0800b43d4001800104ce00140038ae904ce001c3418009001e005c571400f8aaa099c00383631f0213045a68f8905c2103c5628f0f0fee2adc1d08e7c800b003c00282dc801f001487a8ae8800b43d40018f81001e15540008033000a008c381872510821fc4341826722e6133427388eb081e04542ee86f309d20e0400c813d075a1322007d0f500063e047c480010d0600241338033001e005c5938b051646290403387310cce133473a840f00d5005e7c08707002e006e2ee85b91f12006450a8ac507422b9c3338068802f3e042078011958a2b9c266866700320e8473a400f8aaa001613380630b860b847b58e25082a00c40af8717020a023c2324003800200cc87a826700ba001c574800104ce00cc02e800721ea002457180330002000c002871704ce0174341825f22b2405c2ef822f0de21bcc20f805307ee057c23282b5216e0f5c85a800f04660bbc14c81da801f0604116917702a9001600082670066017400390f500062be41b1861f003228541d08ae70dfa1a24749400380c6170c1708273082e0efc1f087170ded0006015800102ce006c2a481a5007e006c000802b02ce15240d2804300ad000600d80110002009c05e8001004e001412e826d003600ac01682210b0a00946cc90e5036e003c00184a5002e00e43178088804b006c0cb87170002) (ReplayFast.packedGroup 3 0x21043c4846900521a0c119808500aa0e3c4ba8a37140206ac0ea400f800a00040018267000e0024011800b124e353402683a506be00dc05186670279002e031800e800b000400182670d0600cc2a580291a9a3e24005801115f20d8c00a83a500be001411982d308aa024c17790c3063e187c70e8ae8802b099c6a680290a961a0c1d2805f04660b4c0108dbb05de1124056832b009208b42ef829b005d004600180010012099c0198d4d0a96002c7c484b305c2005c1b180111db200741e0801515d21a0c7498e1d0d0e0c7c03240118d06170c24c8d4d04ee016c0088015956e19b4574401195be2ba41b184c102ce)) (q (ReplayFast.packedGroup 2 0x3c040008a1e800700044f483891e022852000c00d000243d448188e28003003400080050cfe000c13380c6800b00140008e2f000600140008683000e15240148012800f000c002854720610016000800504ce001c6258003000a249c1d280050002000c13380070046002400589271a9a0134007849d1d8e) (ReplayFast.packedGroup 0 0xd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26608 : (runProg 6 (evenMask 217) (s26608,get4 s26608 0) p26608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h64 h84 h94 h96 h100 h111 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z5337,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z7518,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2648⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4108,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5524 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1972,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u65 Z415 65),Z4624,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5766,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2189,(R u57 Z3020 57)⟩,⟨⟨(R u28 Z556 28),Z4977,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1392 u92 92),Z6892,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u126 Z2386 126),Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z5370,Z797,Z797⟩,⟨(R Z1760 u100 100),Z7699,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2671⟩,⟨⟨Z298,(R (R Z4266 u36 36) u100 100),Z298,Z298⟩,⟨(R u84 Z1009 84),Z5561,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u71 Z2007 71),(R u127 Z2860 127)⟩,⟨⟨Z460,Z4774,Z460,Z460⟩,⟨(R u32 Z1197 32),Z5835,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2239,(R u28 Z3080 28)⟩,⟨⟨(R Z595 u92 92),Z5197,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1464,Z6942,Z1464,Z1464⟩,Z2463,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z5410,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1871,Z2729⟩,⟨⟨(R u71 Z324 71),Z4396,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1049,(R (R Z5668 u36 36) u100 100),Z1049,Z1049⟩,(R Z2077 u100 100),(R Z2903 u64 64)⟩,⟨⟨Z486,(R (R Z4844 u36 36) u100 100),Z486,Z486⟩,⟨(R u121 Z1271 121),Z6335,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2269,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z647,(R (R Z5247 u36 36) u100 100),Z647,Z647⟩,⟨(R u62 Z1510 62),Z7158,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 (R u114 Z2535 114) 121),Z3615⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,⟨(R u114 Z899 114),Z5462,(R u114 Z899 114),(R u114 Z899 114)⟩,Z1924,(R Z2770 u125 125)⟩,⟨⟨(R u7 Z343 7),(R (R Z4507 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1098,(R (R Z5698 u36 36) u100 100),Z1098,Z1098⟩,(R u121 Z2126 121),(R u57 Z2938 57)⟩,⟨⟨Z523,Z4922,Z523,Z523⟩,⟨(R u28 Z1343 28),Z6809,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2295,Z3359⟩,⟨⟨(R Z701 u94 94),Z5305,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7344,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2613,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3753,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R (R Z5354 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z7572,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655⟩,⟨⟨Z265,Z4196,Z265,Z265⟩,⟨(R u84 Z948 84),Z5532,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1976,Z2826⟩,⟨⟨(R u65 Z424 65),Z4660,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2200,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z565 28),Z5010,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6896,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2393 126),Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z806,Z5379,Z806,Z806⟩,(R Z1788 u36 36),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,⟨⟨(R u7 Z308 7),Z4316,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5579,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u71 Z2019 71),(R u127 Z2868 127)⟩,⟨⟨Z472,Z4788,Z472,Z472⟩,⟨(R u84 Z1215 84),Z5869,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2243,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1484,Z6971,Z1484,Z1484⟩,Z2493,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z849 65),Z5427,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1894,Z2741⟩,⟨⟨(R u71 Z329 71),Z4416,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1067,(R (R Z5673 u36 36) u100 100),Z1067,Z1067⟩,(R Z2082 u100 100),Z2911⟩,⟨⟨Z490,Z4856,Z490,Z490⟩,⟨(R u121 Z1279 121),Z6587,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2275,Z3317⟩,⟨⟨Z652,(R (R Z5255 u36 36) u100 100),Z652,Z652⟩,⟨(R u62 Z1518 62),Z7229,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2544 121),Z3642⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3992,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z904 84),Z5471,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1931,(R u62 Z2780 62)⟩,⟨⟨(R u71 Z363 71),Z4528,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R (R Z5705 u36 36) u100 100),Z1103,Z1103⟩,(R Z2159 u46 46),(R u57 Z2948 57)⟩,⟨⟨Z535,Z4935,Z535,Z535⟩,⟨Z1358,Z6849,Z1358,Z1358⟩,(R Z2320 u46 46),Z3385⟩,⟨⟨Z705,(R (R Z5315 u36 36) u100 100),Z705,Z705⟩,⟨(R u32 (R u28 Z1618 28) 32),Z7423,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2620,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R (R Z5359 u36 36) u100 100),Z771,Z771⟩,⟨(R (R Z1735 u36 36) u50 50),Z7637,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2659⟩,⟨⟨Z289,Z4220,Z289,Z289⟩,⟨Z969,Z5540,Z969,Z969⟩,(R u7 Z1986 7),(R Z2850 u63 63)⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5800,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2217,(R u121 Z3048 121)⟩,⟨⟨Z576,Z5031,Z576,Z576⟩,⟨(R u28 Z1410 28),Z6900,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2408,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z810 u96 96),Z5390,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1803,Z2697⟩,⟨⟨(R u7 Z315 7),Z4352,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R (R Z5653 u36 36) u100 100),Z1023,Z1023⟩,(R Z2052 u36 36),Z2884⟩,⟨⟨Z478,Z4804,Z478,Z478⟩,⟨(R u84 Z1227 84),Z6043,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2249,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z625,Z5213,Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),Z6980,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2503 u111 111) u128 128),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z5446 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1905,Z2749⟩,⟨⟨(R u71 Z333 71),(R (R Z4488 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1074,(R (R Z5680 u36 36) u100 100),Z1074,Z1074⟩,(R u57 Z2095 57),Z2923⟩,⟨⟨Z499,Z4874,Z499,Z499⟩,⟨(R u28 Z1291 28),Z6713,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2284,Z3322⟩,⟨⟨Z663,Z5264,Z663,Z663⟩,⟨(R u32 Z1554 32),Z7263,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 Z2551 121),Z3649⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4044,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u114 Z908 114),Z5483,(R u114 Z908 114),(R u114 Z908 114)⟩,Z1951,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z367 71),Z4548,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),Z5727,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2173,(R u121 Z2961 121)⟩,⟨⟨Z543,Z4947,Z543,Z543⟩,⟨Z1384,Z6869,Z1384,Z1384⟩,(R (R Z2344 u111 111) u125 125),Z3422⟩,⟨⟨(R u7 Z714 7),Z5319,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z7443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2632,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z5364,Z785,Z785⟩,⟨(R u114 Z1755 114),Z7654,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2663⟩,⟨⟨Z294,Z4240,Z294,Z294⟩,⟨(R u84 Z1002 84),Z5552,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1993 7),Z2855⟩,⟨⟨Z452,Z4735,Z452,Z452⟩,⟨(R u71 Z1172 71),Z5818,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2235,(R u121 Z3058 121)⟩,⟨⟨Z583,Z5054,Z583,Z583⟩,⟨Z1455,Z6917,Z1455,Z1455⟩,(R Z2427 u63 63),Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z819 1),Z5395,(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z1814 u100 100),(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u71 Z319 71),(R (R Z4376 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1038,(R (R Z5663 u36 36) u100 100),Z1038,Z1038⟩,Z2070,Z2897⟩,⟨⟨Z482,(R (R Z4839 u36 36) u100 100),Z482,Z482⟩,⟨(R u57 Z1248 57),Z6155,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2258,(R u126 Z3207 126)⟩,⟨⟨Z635,Z5224,Z635,Z635⟩,⟨(R Z1499 u125 125),Z7007,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2507,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5451 u36 36) u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,Z1920,Z2764⟩,⟨⟨(R u7 Z339 7),(R (R Z4500 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,(R (R Z5685 u36 36) u100 100),Z1078,Z1078⟩,(R u121 Z2119 121),(R Z2929 u128 128)⟩,⟨⟨Z517,Z4896,Z517,Z517⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6726,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2291,Z3352⟩,⟨⟨Z679,Z5275,Z679,Z679⟩,⟨(R u127 Z1595 127),Z7283,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R u114 Z2608 114) u122 122),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,Z5501,Z935,Z935⟩,Z1961,(R u126 Z2807 126)⟩,⟨⟨Z386,Z4576,Z386,Z386⟩,⟨(R u7 Z1135 7),Z5748,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2183 u122 122),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨(R Z1388 u92 92),Z6887,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2377 126),Z3430⟩,⟨⟨(R u7 Z722 7),Z5324,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),Z7503,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2643,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z5338,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z7520,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R (R Z5527 u36 36) u100 100),Z943,Z943⟩,Z1973,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u65 Z418 65),Z4632,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z558 28),(R (R Z4997 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6893,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2388 126),Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,Z5371,Z799,Z799⟩,⟨Z1765,Z7792,Z1765,Z1765⟩,(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,⟨⟨(R u7 Z304 7),(R (R Z4268 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),Z5562,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u71 Z2010 71),(R u127 Z2862 127)⟩,⟨⟨Z467,Z4782,Z467,Z467⟩,⟨(R Z1205 u20 20),Z5845,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2240 u111 111),(R u28 Z3091 28)⟩,⟨⟨(R Z596 u92 92),Z5198,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1469,Z6950,Z1469,Z1469⟩,(R (R Z2477 u46 46) u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),Z5415,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1874,Z2735⟩,⟨⟨(R u71 Z325 71),Z4404,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,(R (R Z5669 u36 36) u100 100),Z1053,Z1053⟩,(R Z2078 u100 100),(R Z2904 u64 64)⟩,⟨⟨Z487,(R (R Z4845 u36 36) u100 100),Z487,Z487⟩,⟨(R u121 Z1274 121),Z6387,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2271,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z649,(R (R Z5250 u36 36) u100 100),Z649,Z649⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7163,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u121 (R u114 Z2538 114) 121),Z3620⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3984,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),Z5466,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1925,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z4508 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1100,(R (R Z5700 u36 36) u100 100),Z1100,Z1100⟩,(R u121 Z2128 121),(R u57 Z2940 57)⟩,⟨⟨Z525,Z4923,Z525,Z525⟩,⟨(R u28 Z1346 28),Z6820,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2310,Z3373⟩,⟨⟨(R Z702 u94 94),Z5307,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7364,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2614,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R Z5355 u36 36) u100 100),Z758,Z758⟩,⟨(R u65 Z1704 65),Z7612,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656⟩,⟨⟨Z267,Z4200,Z267,Z267⟩,⟨(R u84 Z950 84),Z5535,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1977,(R Z2847 u63 63)⟩,⟨⟨(R u65 Z427 65),Z4668,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5791,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2206,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u28 Z566 28),Z5019,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1404 28),Z6897,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u126 Z2394 126),Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z807 u96 96),Z5380,(R Z807 u96 96),(R Z807 u96 96)⟩,(R Z1789 u36 36),(R u114 Z2693 114)⟩,⟨⟨(R u7 Z309 7),(R (R Z4322 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5581,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u71 Z2022 71),(R u127 Z2869 127)⟩,⟨⟨Z473,Z4789,Z473,Z473⟩,⟨(R u84 Z1220 84),Z6029,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2245,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z609,Z5208,Z609,Z609⟩,⟨Z1485,Z6973,Z1485,Z1485⟩,Z2495,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1895,Z2743⟩,⟨⟨(R u71 Z330 71),(R (R Z4472 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,(R (R Z5676 u36 36) u100 100),Z1070,Z1070⟩,Z2083,Z2914⟩,⟨⟨Z491,Z4857,Z491,Z491⟩,⟨(R u121 Z1280 121),Z6639,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2278,Z3318⟩,⟨⟨Z653,(R (R Z5256 u36 36) u100 100),Z653,Z653⟩,⟨(R u62 Z1519 62),Z7232,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2547 121),Z3644⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4002 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5473,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,Z1937,(R u62 Z2781 62)⟩,⟨⟨(R u71 Z364 71),Z4536,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1118,Z5714,Z1118,Z1118⟩,(R Z2161 u46 46),(R u121 Z2955 121)⟩,⟨⟨Z538,Z4937,Z538,Z538⟩,⟨Z1378,Z6850,Z1378,Z1378⟩,Z2326,Z3386⟩,⟨⟨(R u7 Z707 7),Z5316,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7428,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2621,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,(R (R Z5360 u36 36) u100 100),Z773,Z773⟩,⟨Z1743,Z7639,Z1743,Z1743⟩,Z2660⟩,⟨⟨Z290,Z4224,Z290,Z290⟩,⟨(R u84 Z997 84),Z5544,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1987 7),(R Z2851 u63 63)⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5809,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2223,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z577,Z5040,Z577,Z577⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6909,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2423,Z3498⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨Z811,Z5392,Z811,Z811⟩,Z1805,(R u84 Z2699 84)⟩,⟨⟨(R u7 Z316 7),Z4356,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,(R (R Z5655 u36 36) u100 100),Z1025,Z1025⟩,(R Z2053 u36 36),Z2885⟩,⟨⟨Z479,Z4811,Z479,Z479⟩,⟨(R Z1232 u96 96),Z6087,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2252,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z629,Z5219,Z629,Z629⟩,⟨(R (R Z1496 u94 94) u125 125),Z6983,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2504 u111 111) u128 128),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R (R Z5447 u36 36) u100 100),Z859,Z859⟩,Z1909,Z2757⟩,⟨⟨Z334,(R (R Z4494 u36 36) u100 100),Z334,Z334⟩,⟨Z1075,(R (R Z5682 u36 36) u100 100),Z1075,Z1075⟩,(R u121 Z2112 121),(R Z2925 u128 128)⟩,⟨⟨Z503,Z4878,Z503,Z503⟩,⟨(R u28 Z1302 28),Z6722,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2287,Z3326⟩,⟨⟨(R Z675 u46 46),Z5265,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 Z1555 32),Z7266,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u114 Z2589 114),Z3651⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,⟨(R u114 Z909 114),Z5486,(R u114 Z909 114),(R u114 Z909 114)⟩,Z1953,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z368 71),Z4556,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5730,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2175,(R u121 Z2962 121)⟩,⟨⟨Z544,Z4948,Z544,Z544⟩,⟨Z1385,Z6884,Z1385,Z1385⟩,(R (R Z2345 u111 111) u125 125),Z3425⟩,⟨⟨(R u7 Z716 7),Z5320,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z7464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2633,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z788,Z5365,Z788,Z788⟩,⟨Z1756,Z7658,Z1756,Z1756⟩,Z2664⟩,⟨⟨Z295,Z4244,Z295,Z295⟩,⟨(R u84 Z1003 84),Z5556,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1995 7),(R u127 Z2856 127)⟩,⟨⟨Z453,Z4747,Z453,Z453⟩,⟨(R u71 Z1174 71),Z5829,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2236 u111 111),(R u121 Z3059 121)⟩,⟨⟨Z587,Z5193,Z587,Z587⟩,⟨Z1458,Z6920,Z1458,Z1458⟩,Z2454,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z5400,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1815 u100 100),(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u71 Z320 71),Z4380,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1041,(R (R Z5664 u36 36) u100 100),Z1041,Z1041⟩,Z2071,(R Z2899 u64 64)⟩,⟨⟨Z483,(R (R Z4840 u36 36) u100 100),Z483,Z483⟩,⟨(R u121 Z1265 121),Z6175,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2261,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z641,Z5231,Z641,Z641⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7064,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u57 Z2518 57),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z5452 u36 36) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1921,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z340 7),(R (R Z4504 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R (R Z5689 u36 36) u100 100),Z1079,Z1079⟩,(R u121 Z2121 121),(R Z2930 u128 128)⟩,⟨⟨Z518,Z4899,Z518,Z518⟩,⟨(R (R Z1339 u94 94) u122 122),Z6755,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R Z2292 u100 100),Z3353⟩,⟨⟨Z680,Z5282,Z680,Z680⟩,⟨(R u127 Z1597 127),Z7301,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R u114 Z2610 114) u122 122),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4088,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),Z5504,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1962,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z387,Z4580,Z387,Z387⟩,⟨(R u7 Z1137 7),Z5750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2185 u122 122),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u28 Z552 28),Z4964,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1389 u92 92),Z6888,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2380 126),Z3441⟩,⟨⟨(R u7 Z723 7),Z5325,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z7508,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2645,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z5352 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z7537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2651⟩,⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R u84 Z945 84),(R (R Z5529 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1974,(R u126 Z2818 126)⟩,⟨⟨(R u65 Z421 65),Z4636,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5781,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2196,(R u57 Z3022 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z4999 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z6894,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2390 126),Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z802,Z5375,Z802,Z802⟩,⟨Z1779,Z7822,Z1779,Z1779⟩,(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,⟨⟨(R u7 Z305 7),Z4304,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1015 84),Z5564,(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u71 Z2013 71),(R u127 Z2865 127)⟩,⟨⟨Z469,Z4784,Z469,Z469⟩,⟨(R u84 Z1209 84),Z5850,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2241 u111 111),(R Z3092 u64 64)⟩,⟨⟨(R Z597 u92 92),Z5204,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1470,Z6955,Z1470,Z1470⟩,(R (R Z2480 u46 46) u64 64),Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R (R Z5419 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1879,Z2738⟩,⟨⟨(R u71 Z326 71),Z4408,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R (R Z5670 u36 36) u100 100),Z1056,Z1056⟩,(R Z2079 u100 100),Z2907⟩,⟨⟨Z488,(R (R Z4846 u36 36) u100 100),Z488,Z488⟩,⟨(R u121 Z1276 121),Z6435,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2272,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z650,(R (R Z5253 u36 36) u100 100),Z650,Z650⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7200,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R u121 (R u114 Z2541 114) 121),Z3632⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3986,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z902 84),Z5468,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1927,Z2772⟩,⟨⟨(R u71 Z361 71),Z4516,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1101,(R (R Z5702 u36 36) u100 100),Z1101,Z1101⟩,Z2131,(R u57 Z2941 57)⟩,⟨⟨Z526,(R (R Z4925 u36 36) u100 100),Z526,Z526⟩,⟨(R u28 Z1347 28),Z6822,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2316 u46 46),Z3382⟩,⟨⟨(R Z703 u94 94),Z5308,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 Z1614 32),Z7393,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2616,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z769,(R (R Z5356 u36 36) u100 100),Z769,Z769⟩,⟨Z1706,Z7622,Z1706,Z1706⟩,Z2657⟩,⟨⟨Z271,(R (R Z4208 u36 36) u100 100),Z271,Z271⟩,⟨(R u84 Z952 84),Z5538,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1981 7),Z2848⟩,⟨⟨(R u65 Z428 65),Z4696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5793,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,(R u121 Z3046 121)⟩,⟨⟨Z573,Z5022,Z573,Z573⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6898 u111 111),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2402,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z808 u96 96),Z5385,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1790 u36 36),(R u114 Z2694 114)⟩,⟨⟨(R u7 Z312 7),Z4328,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5582,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z2030,Z2874⟩,⟨⟨Z476,Z4797,Z476,Z476⟩,⟨(R u84 Z1221 84),Z6031,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2246,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z615,Z5211,Z615,Z615⟩,⟨Z1487,Z6976,Z1487,Z1487⟩,Z2498,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),(R (R Z5444 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1897,Z2744⟩,⟨⟨(R u71 Z331 71),(R (R Z4476 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1072,(R (R Z5677 u36 36) u100 100),Z1072,Z1072⟩,(R u57 Z2086 57),Z2916⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨Z1282,Z6675,Z1282,Z1282⟩,Z2280,Z3319⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨(R u62 Z1520 62),Z7239,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2548 121),Z3645⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4004 u36 36) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5476,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R Z1945 u46 46),(R u62 Z2786 62)⟩,⟨⟨(R u71 Z365 71),Z4540,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1123 u94 94),Z5715,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2162 u46 46),(R u121 Z2956 121)⟩,⟨⟨Z540,Z4938,Z540,Z540⟩,⟨Z1379,Z6857,Z1379,Z1379⟩,Z2330,Z3388⟩,⟨⟨(R u7 Z710 7),Z5317,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7430,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2623,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z774 32),(R (R Z5361 u36 36) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u114 Z1744 114),Z7641,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2661⟩,⟨⟨Z292,Z4228,Z292,Z292⟩,⟨(R u84 Z999 84),Z5548,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1990 7),Z2852⟩,⟨⟨Z440,Z4724,Z440,Z440⟩,⟨(R u71 Z1169 71),Z5812,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2224,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z579,Z5049,Z579,Z579⟩,⟨Z1447,Z6911,Z1447,Z1447⟩,(R Z2425 u63 63),Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5393,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1808,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z317 7),Z4360,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1028,(R (R Z5660 u36 36) u100 100),Z1028,Z1028⟩,Z2054,Z2888⟩,⟨⟨Z480,Z4824,Z480,Z480⟩,⟨Z1235,Z6095,Z1235,Z1235⟩,Z2254,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z631,Z5220,Z631,Z631⟩,⟨(R (R Z1497 u94 94) u125 125),Z6988,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2505 u111 111) u128 128),Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R (R Z5449 u36 36) u100 100),Z864,Z864⟩,Z1914,Z2758⟩,⟨⟨(R u7 Z335 7),(R (R Z4495 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R (R Z5683 u36 36) u100 100),Z1076,Z1076⟩,(R u121 Z2115 121),(R Z2926 u128 128)⟩,⟨⟨Z514,Z4881,Z514,Z514⟩,⟨Z1322,Z6723,Z1322,Z1322⟩,(R Z2289 u100 100),Z3335⟩,⟨⟨(R Z676 u46 46),Z5266,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1579 u63 63),Z7267,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u114 Z2596 114),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4064,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 Z910 114),Z5489,(R u114 Z910 114),(R u114 Z910 114)⟩,Z1954,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨(R u71 Z369 71),Z4560,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,Z2177,(R u121 Z2963 121)⟩,⟨⟨Z545,Z4949,Z545,Z545⟩,⟨Z1386,Z6885,Z1386,Z1386⟩,(R Z2346 u125 125),Z3427⟩,⟨⟨(R u7 Z719 7),Z5322,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z7475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2635,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z5368,Z791,Z791⟩,⟨(R u114 Z1757 114),Z7683,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2665⟩,⟨⟨Z296,Z4248,Z296,Z296⟩,⟨(R u84 Z1006 84),Z5557,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u7 Z1996 7),Z2858⟩,⟨⟨Z456,Z4749,Z456,Z456⟩,⟨(R u71 Z1175 71),Z5830,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2237 u111 111),(R u121 Z3060 121)⟩,⟨⟨Z590,Z5194,Z590,Z590⟩,⟨Z1459,Z6928,Z1459,Z1459⟩,Z2459,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),Z5401,(R u1 Z825 1),(R u1 Z825 1)⟩,(R Z1816 u100 100),Z2719⟩,⟨⟨(R u71 Z321 71),Z4384,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R (R Z5665 u36 36) u100 100),Z1044,Z1044⟩,Z2072,(R Z2900 u64 64)⟩,⟨⟨Z484,(R (R Z4841 u36 36) u100 100),Z484,Z484⟩,⟨(R u121 Z1268 121),Z6209,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2264 u36 36),(R u127 Z3255 127)⟩,⟨⟨Z644,Z5232,Z644,Z644⟩,⟨(R u62 Z1507 62),Z7078,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u57 Z2521 57),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5457,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,Z1922,(R Z2767 u125 125)⟩,⟨⟨(R u7 Z341 7),(R (R Z4505 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,(R (R Z5690 u36 36) u100 100),Z1082,Z1082⟩,(R u121 Z2123 121),(R u57 Z2935 57)⟩,⟨⟨Z519,Z4901,Z519,Z519⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6770,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2293 u100 100),Z3355⟩,⟨⟨Z696,Z5287,Z696,Z696⟩,⟨(R u127 Z1598 127),Z7303,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R u114 Z2611 114) u122 122),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4092,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),Z5506,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1963,(R u126 Z2812 126)⟩,⟨⟨(R u1 Z389 1),Z4584,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5756,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2187 u122 122),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u28 Z554 28),Z4969,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1390 u92 92),Z6889,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2382 126),Z3443⟩,⟨⟨(R u7 Z725 7),(R (R Z5328 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z7510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2646,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R (R Z5353 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z7569,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2652⟩,⟨⟨Z263,Z4192,Z263,Z263⟩,⟨(R u84 Z947 84),(R (R Z5530 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1975,Z2825⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5784,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2198,(R u57 Z3032 57)⟩,⟨⟨Z564,(R (R Z5000 u36 36) u100 100),Z564,Z564⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6895,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u126 Z2391 126),Z3451⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z805 u96 96),Z5377,(R Z805 u96 96),(R Z805 u96 96)⟩,(R Z1787 u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z306 7),Z4308,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5570,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u71 Z2016 71),(R u127 Z2866 127)⟩,⟨⟨Z470,(R (R Z4787 u36 36) u100 100),Z470,Z470⟩,⟨Z1212,Z5864,Z1212,Z1212⟩,Z2242,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R Z598 u92 92),Z5205,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1472,Z6957,Z1472,Z1472⟩,Z2491,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1893,Z2740⟩,⟨⟨(R u71 Z327 71),Z4412,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R (R Z5672 u36 36) u100 100),Z1058,Z1058⟩,(R Z2081 u100 100),Z2910⟩,⟨⟨Z489,(R (R Z4847 u36 36) u100 100),Z489,Z489⟩,⟨(R u121 Z1277 121),Z6477,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2274,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z651,(R (R Z5254 u36 36) u100 100),Z651,Z651⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7227,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u121 (R u114 Z2542 114) 121),Z3633⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3990,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5470,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,Z1928,(R u62 Z2774 62)⟩,⟨⟨(R u71 Z362 71),Z4524,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1102,(R (R Z5703 u36 36) u100 100),Z1102,Z1102⟩,(R Z2157 u46 46),(R u57 Z2943 57)⟩,⟨⟨Z529,Z4927,Z529,Z529⟩,⟨(R u28 Z1349 28),Z6830,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2318 u46 46),Z3384⟩,⟨⟨(R Z704 u94 94),Z5310,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7399,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2619,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z770 32),(R (R Z5358 u36 36) u100 100),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z7634,Z1712,Z1712⟩,Z2658⟩,⟨⟨Z287,Z4216,Z287,Z287⟩,⟨Z958,Z5539,Z958,Z958⟩,(R u7 Z1984 7),(R Z2849 u63 63)⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5794,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2212,(R u121 Z3047 121)⟩,⟨⟨Z574,Z5027,Z574,Z574⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6899,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2405,Z3458⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z809 u96 96),Z5387,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1791,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5584,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,Z2044,Z2878⟩,⟨⟨Z477,(R (R Z4801 u36 36) u100 100),Z477,Z477⟩,⟨Z1224,Z6041,Z1224,Z1224⟩,Z2248,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z621,Z5212,Z621,Z621⟩,⟨Z1490,Z6978,Z1490,Z1490⟩,(R (R Z2501 u111 111) u128 128),Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),(R (R Z5445 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1903,Z2748⟩,⟨⟨(R u71 Z332 71),(R (R Z4484 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1073,(R (R Z5678 u36 36) u100 100),Z1073,Z1073⟩,(R u57 Z2089 57),Z2920⟩,⟨⟨Z493,Z4871,Z493,Z493⟩,⟨(R u28 Z1290 28),(R Z6691 u111 111),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2281,Z3321⟩,⟨⟨Z657,Z5259,Z657,Z657⟩,⟨Z1553,Z7246,Z1553,Z1553⟩,(R u121 Z2550 121),Z3647⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4042,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,Z5478,Z907,Z907⟩,(R Z1949 u46 46),(R u62 Z2787 62)⟩,⟨⟨(R u71 Z366 71),Z4544,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),Z5722,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2164,(R u121 Z2957 121)⟩,⟨⟨Z541,(R (R Z4940 u36 36) u100 100),Z541,Z541⟩,⟨Z1381,Z6858,Z1381,Z1381⟩,(R (R Z2342 u111 111) u125 125),Z3390⟩,⟨⟨(R u7 Z713 7),Z5318,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z7438,Z1659,Z1659⟩,Z2629,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z777 32),Z5363,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u114 Z1746 114),Z7653,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2662⟩,⟨⟨Z293,Z4236,Z293,Z293⟩,⟨(R u84 Z1000 84),Z5549,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u7 Z1992 7),(R u127 Z2853 127)⟩,⟨⟨Z450,Z4734,Z450,Z450⟩,⟨(R u71 Z1171 71),Z5814,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2230,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z581,Z5052,Z581,Z581⟩,⟨Z1450,Z6912,Z1450,Z1450⟩,(R Z2426 u63 63),Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z5394,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1813 u100 100),(R u114 Z2703 114)⟩,⟨⟨(R u71 Z318 71),Z4364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1032,(R (R Z5661 u36 36) u100 100),Z1032,Z1032⟩,(R Z2055 u36 36),Z2890⟩,⟨⟨Z481,(R (R Z4838 u36 36) u100 100),Z481,Z481⟩,⟨(R u57 Z1242 57),Z6151,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2255,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z632,(R (R Z5223 u36 36) u100 100),Z632,Z632⟩,⟨(R (R Z1498 u94 94) u125 125),Z6990,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2506 u128 128),Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5450 u36 36) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1919,Z2761⟩,⟨⟨(R u7 Z337 7),(R (R Z4496 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5684 u36 36) u100 100),Z1077,Z1077⟩,(R u121 Z2117 121),(R Z2928 u128 128)⟩,⟨⟨Z515,Z4887,Z515,Z515⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6725,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2290 u100 100),Z3351⟩,⟨⟨(R Z678 u46 46),Z5274,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u127 Z1592 127),Z7278,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R u114 Z2607 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4068,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z5492,Z917,Z917⟩,Z1957,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z370 71),Z4564,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5747,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2180,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z546,Z4950,Z546,Z546⟩,⟨Z1387,Z6886,Z1387,Z1387⟩,(R (R Z2347 u111 111) u125 125),Z3428⟩,⟨⟨(R u7 Z720 7),Z5323,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1674 1),Z7479,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2642,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z795,Z5369,Z795,Z795⟩,⟨(R u114 Z1758 114),Z7698,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2666⟩,⟨⟨Z297,Z4260,Z297,Z297⟩,⟨(R u84 Z1008 84),Z5559,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1997 7),(R u127 Z2859 127)⟩,⟨⟨Z459,Z4768,Z459,Z459⟩,⟨Z1182,Z5833,Z1182,Z1182⟩,(R Z2238 u111 111),Z3071⟩,⟨⟨(R Z593 u92 92),(R (R Z5196 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z6934,Z1461,Z1461⟩,Z2461,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z5409,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1817,Z2722⟩,⟨⟨(R u71 Z322 71),Z4392,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R (R Z5667 u36 36) u100 100),Z1046,Z1046⟩,Z2076,(R Z2902 u64 64)⟩,⟨⟨Z485,(R (R Z4842 u36 36) u100 100),Z485,Z485⟩,⟨(R u121 Z1270 121),Z6219,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2267 u36 36),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨Z646,Z5233,Z646,Z646⟩,⟨(R u62 Z1509 62),Z7106,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2522 57),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3927 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z897 114),Z5461,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1923,(R Z2769 u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4506 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R (R Z5691 u36 36) u100 100),Z1088,Z1088⟩,(R u121 Z2125 121),(R u57 Z2937 57)⟩,⟨⟨Z522,Z4921,Z522,Z522⟩,⟨Z1341,Z6772,Z1341,Z1341⟩,(R Z2294 u100 100),Z3357⟩,⟨⟨(R Z699 u94 94),Z5290,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1600 u96 96),Z7332,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R u114 Z2612 114) u122 122),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4096,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z941 u20 20),(R (R Z5521 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1966,(R u126 Z2813 126)⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2188 u122 122),Z3018⟩,⟨⟨Z555,Z4975,Z555,Z555⟩,⟨(R Z1391 u92 92),Z6890,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 Z2384 126),Z3445⟩,⟨⟨(R u71 Z733 71),Z5336,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z7513,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2647,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26608 ok26608)
