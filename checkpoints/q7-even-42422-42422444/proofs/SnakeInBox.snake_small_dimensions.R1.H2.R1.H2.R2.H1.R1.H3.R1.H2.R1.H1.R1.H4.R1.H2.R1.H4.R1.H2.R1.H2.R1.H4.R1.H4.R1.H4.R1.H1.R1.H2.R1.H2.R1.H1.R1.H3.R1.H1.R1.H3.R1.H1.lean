import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29812 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441023) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 999917872384557144) (lf 125905692565667) (lf 125905692565667)) (lf 12027736550504854511682) (lf 9076843046387410583718)) (node (node (lf 1302673) (lf 98967321215016) (lf 1302673) (lf 1302673)) (node (lf 1044931881915957412) (lf 6125012663782550487052) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 12396644407632502292496) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 7822257256844736544822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 8560036935707285307424) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076798002144061571270) (lf 3293467)) (node (node (lf 10805813389) (lf 116561923440716) (lf 10805813389) (lf 10805813389)) (node (lf 1532085) (lf 8560262135479863541828) (lf 1532085) (lf 1532085)) (lf 53332287299617) (lf 3375445))) (node (node (node (lf 4630585349) (lf 112160387203096) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 6493920521460625080328) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 120410416455883) (lf 132506789388457)) (node (node (lf 9731940489) (lf 119858042454056) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 8560081960708442816524) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 8523800631)) (node (node (lf 1253401) (lf 131953610063926) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 972865487824945184) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3244331)) (node (node (lf 1564831) (lf 9371981933915436531796) (lf 1564831) (lf 1564831)) (lf 140200551866527) (lf 7181475939) (lf 3440993))) (node (node (node (lf 1188963496839159812) (lf 8412490002516081475612) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 26940786663461) (lf 7969741112153366380552) (lf 26940786663461) (lf 26940786663461)) (lf 44535388921869) (lf 129207784521898)) (node (node (lf 14161191059) (lf 139649520484396) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 7305649324896429572116) (lf 11879686315) (lf 11879686315)) (lf 1744981) (lf 1720444884563509310)) (node (node (lf 119307817394313) (lf 139650460008506) (lf 119307817394313) (lf 119307817394313)) (node (lf 12148170917) (lf 8560289139485441769508) (lf 12148170917) (lf 12148170917)) (lf 69825498701911) (lf 3391803)) (node (node (lf 123705863905425) (lf 126458467762266) (lf 123705863905425) (lf 123705863905425)) (lf 5033730115) (lf 57731139018789) (lf 3441003))) (node (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670217) (lf 1044909887723470856) (lf 3288670217) (lf 3288670217)) (lf 5436465223) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 112162266251316) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 7969714100451206758426) (lf 4228243495) (lf 4228243495)) (lf 12618104422856315822162) (lf 3211529)) (node (node (lf 981871590655615122) (lf 128657491050586) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 434217) (lf 7969849220534656024624) (lf 434217) (lf 434217)) (lf 122610245099727) (lf 3260743)) (node (node (lf 12013854883) (lf 131957099724906) (lf 12013854883) (lf 12013854883)) (lf 125907840311491) (lf 65428391796839) (lf 3506547)))) (node (node (node (node (lf 1161964990027153412) (lf 85772107743256) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 99517145063557) (lf 5682227753418909384712) (lf 99517145063557) (lf 99517145063557)) (lf 117661570228418) (lf 62129454243941)) (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (node (lf 1044931881915941000) (lf 6125039685380314759180) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 123709085573325) (lf 2023635)) (node (node (lf 14429659283) (lf 1490998) (lf 14429659283) (lf 14429659283)) (node (lf 97318390276241) (lf 7453277327278972731424) (lf 97318390276241) (lf 97318390276241)) (lf 53332287348761) (lf 3490077)) (node (node (lf 4228128799) (lf 125358016593996) (lf 4228128799) (lf 4228128799)) (node (lf 1482909) (lf 8560289163674697580624) (lf 1482909) (lf 1482909)) (lf 1585320401054597152) (lf 3408215))) (node (node (node (lf 10000343173) (lf 119856968712216) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774371) (lf 6125039683181291503624) (lf 127004935774371) (lf 127004935774371)) (lf 129207314784459) (lf 128108541542568)) (node (node (lf 10805715081) (lf 126455112319016) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 909804097925365772) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5839151171) (lf 17114783975)) (node (node (lf 2214797321) (lf 126456320278586) (lf 2214797321) (lf 2214797321)) (node (lf 12148170899) (lf 7231889378995314442276) (lf 12148170899) (lf 12148170899)) (lf 122610245066955) (lf 3375405)) (node (node (lf 18143888220177) (lf 131955623329876) (lf 18143888220177) (lf 18143888220177)) (lf 1144019321196298414) (lf 15504023779) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 8412526031313100505116) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670247) (lf 6494019600652427411464) (lf 3288670247) (lf 3288670247)) (lf 1495239061920104460) (lf 69826572574823)) (node (node (lf 12013756563) (lf 9371900847131911159852) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 8560036929110215540756) (lf 11879686309) (lf 11879686309)) (lf 12544308436063486509076) (lf 140204243140798)) (node (node (lf 50031738724379) (lf 131955086458956) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 8560081975002093977638) (lf 1499191) (lf 1499191)) (lf 69825364451359) (lf 3244351)) (node (node (lf 1008894837821505680) (lf 125359358771296) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14161584323) (lf 13134604255219358924836) (lf 3260783))) (node (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (node (lf 89464347790445215167578120) (lf 6124985642184786214924) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7449731147) (lf 1657386792661942320)) (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 8191147086930162090010) (lf 11879702695) (lf 11879702695)) (lf 135804653084887) (lf 3244301)) (node (node (lf 1286173) (lf 128657893703776) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 8191264192615101841456) (lf 1531963) (lf 1531963)) (lf 140202699579599) (lf 3195211)) (node (node (lf 8338730055520019054755) (lf 720652914045222924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907840311429) (lf 61029808136231) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 94568200896536) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 6272523563778688778248) (lf 125906229436549) (lf 125906229436549)) (lf 1035945575865442498) (lf 1621357445551800420)) (node (node (lf 1140957193) (lf 131952670539816) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783114616866) (lf 7969714092754625363980) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 123709085556881) (lf 1728691)) (node (node (lf 14429708435) (lf 8043735279319965663286) (lf 14429708435) (lf 14429708435)) (node (lf 797232803100295312) (lf 7674701306558673305632) (lf 797232803100295312) (lf 797232803100295312)) (lf 123709622509721) (lf 3211559)) (node (node (lf 6375858207) (lf 139651667968076) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 1044957166723465310) (lf 4228341815) (lf 4228341815)) (lf 123709622460577) (lf 3473755))) (node (node (node (lf 11074117765) (lf 128653061865496) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 6272631650169745866760) (lf 100617059360931) (lf 100617059360931)) (lf 129207314768067) (lf 61030076604459)) (node (node (lf 14027071633) (lf 98967589650476) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 6125012668180596998164) (lf 26941055131661) (lf 26941055131661)) (lf 14295916739) (lf 16577781943)) (node (node (lf 10268876937) (lf 117660227125306) (lf 10268876937) (lf 10268876937)) (node (lf 12550824099) (lf 8191147092427720228900) (lf 12550824099) (lf 12550824099)) (lf 122060489244826) (lf 3211569)) (node (node (lf 6509830173) (lf 123159664394326) (lf 6509830173) (lf 6509830173)) (lf 9371806279240076607646) (lf 15772475619) (lf 3408231))) (node (node (node (lf 92368641532036) (lf 7822239228152575868956) (lf 92368641532036) (lf 92368641532036)) (node (lf 7046766631) (lf 8560081958509419560968) (lf 7046766631) (lf 7046766631)) (lf 114912724033677) (lf 110621361578709332567834702)) (node (node (lf 29139004497941) (lf 125355869110316) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 7674755343157132083220) (lf 1433647) (lf 1433647)) (lf 118761551708356) (lf 3187075)) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12282388647) (lf 7969786166841337839658) (lf 12282388647) (lf 12282388647)) (lf 105785658223678075989245982) (lf 3408193)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (lf 15235342531) (lf 128108474179749) (lf 3375473))) (node (node (node (lf 918828892453732493) (lf 125354795368476) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318121824393) (lf 7231790286609372577804) (lf 97318121824393) (lf 97318121824393)) (lf 14027448523) (lf 16175136944)) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 8560226083593100328986) (lf 12819226791) (lf 12819226791)) (lf 16577667287) (lf 3244303)) (node (node (lf 18143888187405) (lf 1867876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 1044931877956026416) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9371954918371161194654) (lf 3375437)) (node (node (lf 55528894308389) (lf 855768599447978010) (lf 55528894308389) (lf 55528894308389)) (lf 1026932878448541828) (lf 128108608643239) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 9371765728147973521432) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8559919828922833928200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12175328513094859710530) (lf 1621357445551783976)) (node (node (lf 5435957257) (lf 116559507521576) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 8560036924712169029644) (lf 102815948431523) (lf 102815948431523)) (lf 1008921229322190992) (lf 958517)) (node (node (lf 117658348617874) (lf 8634103147273783115830) (lf 117658348617874) (lf 117658348617874)) (node (lf 1080961229026295952) (lf 7969903254934091546656) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 119311374647448) (lf 3326247)) (node (node (lf 14966595743) (lf 125358553464916) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 1013431976446263456) (lf 3277151))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583082487970) (lf 8560027915313891016712) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1053962173263995074) (lf 129207851638955)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (node (lf 1351106279510458380) (lf 6272613642368306118676) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14430134419) (lf 2089087)) (node (node (lf 14563877001) (lf 9371972912422530613306) (lf 14563877001) (lf 14563877001)) (node (lf 3557187621) (lf 891802893555384356) (lf 3557187621) (lf 3557187621)) (lf 1826911) (lf 3522869)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 401441) (lf 15772442787) (lf 3309929))) (node (node (node (lf 42334217805837) (lf 112160655638556) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128485) (lf 8560199052099731406856) (lf 57727649128485) (lf 57727649128485)) (lf 112713499443340) (lf 110621361574202983892762670)) (node (node (lf 46732801187861) (lf 131952938975276) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1044916484793237524) (lf 7449485359) (lf 7449485359)) (lf 118761551593620) (lf 3318163)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161190) (lf 8560145027595900534826) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025162959) (lf 3227973)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 1613893) (lf 125909249589412) (lf 3482023))) (node (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 7969660049559096819724) (lf 128104984289445) (lf 128104984289445)) (lf 14966972619) (lf 958515)) (node (node (lf 6641530511650192507012) (lf 126455917625396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703017) (lf 6272631663363885400096) (lf 3288703017) (lf 3288703017)) (lf 135804653068487) (lf 3195157)) (node (node (lf 1279039888305586188) (lf 1917034) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325083) (lf 936853183480332350) (lf 12819325083) (lf 12819325083)) (lf 1843297) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 936845487368699952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630279) (lf 135805189808295) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 118755108438104) (lf 125906229436579) (lf 125906229436579)) (lf 127007486173379) (lf 1108013067185733798)) (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 7010456379322219577356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12396716465226540220432) (lf 679987)) (node (node (lf 7822230220957885309060) (lf 8633913996089433210934) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 97318524526761) (lf 6494019613846566944800) (lf 97318524526761) (lf 97318524526761)) (lf 1777753) (lf 3375389)) (node (node (lf 720662262378037388) (lf 117661435084876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532077) (lf 1044942873072304196) (lf 1532077) (lf 1532077)) (lf 1585320401457315920) (lf 3424597))) (node (node (node (lf 1409392645) (lf 116558433779736) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109426215) (lf 8559955857719852957704) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 129206509478091) (lf 131957033582820)) (node (node (lf 10805715085) (lf 8486511172588747358248) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 7969849200743446724620) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839167571) (lf 7986798679)) (node (node (lf 18143619751945) (lf 139650191573046) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 6494001601647080685604) (lf 3959873587) (lf 3959873587)) (lf 1558297154224275530) (lf 3260715)) (node (node (lf 1826975) (lf 8855491114249139077204) (lf 1826975) (lf 1826975)) (lf 140200551833775) (lf 7181492323) (lf 3490145))) (node (node (node (lf 1188972292932182020) (lf 94568469331996) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 2751782949) (lf 8191102041038283653128) (lf 2751782949) (lf 2751782949)) (lf 42336231399437) (lf 129207784521898)) (node (node (lf 1269907) (lf 112161729380396) (lf 1269907) (lf 1269907)) (node (lf 97318390292621) (lf 7969732111551181389844) (lf 97318390292621) (lf 97318390292621)) (lf 12544308436063486623812) (lf 1720444884026638398)) (node (node (lf 972865490711117960) (lf 119860458373196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148170901) (lf 1044925280886259748) (lf 12148170901) (lf 12148170901)) (lf 53332690001951) (lf 3473723)) (node (node (lf 725166411895472272) (lf 128657491050586) (lf 725166411895472272) (lf 725166411895472272)) (lf 5033746499) (lf 13134604255219359170628) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 1277980) (lf 112710479126669) (lf 112710479126669)) (node (lf 7046832169) (lf 5682263784414951669772) (lf 7046832169) (lf 7046832169)) (lf 6376005711) (lf 62129454063665)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 8560009910810986151962) (lf 7449468967) (lf 7449468967)) (lf 119311441748167) (lf 3227913)) (node (node (lf 981886983952629915) (lf 131956025983066) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 434201) (lf 8191210149419573297200) (lf 434201) (lf 434201)) (lf 140202699612375) (lf 3293511)) (node (node (lf 15235080355) (lf 139653681234026) (lf 15235080355) (lf 15235080355)) (lf 125908377182403) (lf 61029942616135) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 5903588682303826657288) (lf 125906229469349) (lf 125906229469349)) (lf 126457663250626) (lf 57731273498665)) (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 6272613637970259607564) (lf 1400875) (lf 1400875)) (lf 132505178595533) (lf 2023603)) (node (node (lf 12282224793) (lf 139650191573046) (lf 12282224793) (lf 12282224793)) (node (lf 132503030833321) (lf 7969786161343779700768) (lf 132503030833321) (lf 132503030833321)) (lf 53332287332377) (lf 3522845)) (node (node (lf 6375612447) (lf 126457528238156) (lf 6375612447) (lf 6375612447)) (node (lf 1417373) (lf 1044949470142070864) (lf 1417373) (lf 1417373)) (lf 123710025179345) (lf 3424599))) (node (node (node (lf 11074084997) (lf 123155503644696) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 6493974564656153624584) (lf 100617059377319) (lf 100617059377319)) (lf 120410416439491) (lf 131957033582760)) (node (node (lf 11879456905) (lf 128654135607336) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 8191327223218675843084) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5839151123) (lf 17114783959)) (node (node (lf 48930482233353) (lf 1523770) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550856883) (lf 7969759141945038684196) (lf 12550856883) (lf 12550856883)) (lf 122610245066907) (lf 3457325)) (node (node (lf 2214830105) (lf 9372026969911710318676) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298398) (lf 15772459235) (lf 3457381))) (node (node (node (lf 92919001391241) (lf 8633886960198017777692) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 8560054936911655288840) (lf 26940786663433) (lf 26940786663433)) (lf 1495237412451287052) (lf 69826572574767)) (node (node (lf 14161240211) (lf 117659287601196) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 747678909386244116) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530437) (lf 17114579134)) (node (node (lf 50031738740763) (lf 1671244) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309031) (lf 8560199068592405823526) (lf 4228309031) (lf 4228309031)) (lf 105784551419033653416149022) (lf 3277119)) (node (node (lf 1008894837821472912) (lf 126458870415456) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 15235326147) (lf 128108474425541) (lf 3285391))) (node (node (node (lf 774704907479523460) (lf 8486484144393913319452) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318121824421) (lf 6272559594774731063308) (lf 97318121824421) (lf 97318121824421)) (lf 6375989319) (lf 1657386792259289136)) (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 8560081968405024210970) (lf 12819243183) (lf 12819243183)) (lf 14967054551) (lf 3293453)) (node (node (lf 18143888236565) (lf 131956428636256) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8191327243009885143088) (lf 34638576050203) (lf 34638576050203)) (lf 140202699579551) (lf 3244363)) (node (node (lf 1351717) (lf 792710508083281932) (lf 1351717) (lf 1351717)) (lf 125908377182341) (lf 108203214782563847118798886) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 6493884492663606050824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1663051) (lf 13282160193960349040680)) (node (node (lf 5435957261) (lf 1376296) (lf 5435957261) (lf 5435957261)) (node (lf 10994736881380318601250) (lf 7969732107153134878732) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 132505178579089) (lf 135255098540210)) (node (node (lf 14429905043) (lf 116560447045686) (lf 14429905043) (lf 14429905043)) (node (lf 1080961229026328744) (lf 7969849211738563002400) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 123709622493337) (lf 3227943)) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 123709958062288) (lf 3490139))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 6493992579054663139336) (lf 127005875298467) (lf 127005875298467)) (lf 981897982156300482) (lf 1630363545429098570)) (node (node (lf 14027202705) (lf 8633895976193365557292) (lf 14027202705) (lf 14027202705)) (node (lf 24741897609229) (lf 7010456383720266088468) (lf 24741897609229) (lf 24741897609229)) (lf 14295916691) (lf 16577650871)) (node (node (lf 14563877013) (lf 119859250413626) (lf 14563877013) (lf 14563877013)) (node (lf 12550824083) (lf 8560081973902582349860) (lf 12550824083) (lf 12550824083)) (lf 122060489179290) (lf 3244337)) (node (node (lf 6509830169) (lf 125358687682646) (lf 6509830169) (lf 6509830169)) (lf 516145) (lf 15504007363) (lf 3424615))) (node (node (node (lf 92369178402948) (lf 8633895967397272535068) (lf 92369178402948) (lf 92369178402948)) (node (lf 57727112241161) (lf 7969849198544423469064) (lf 57727112241161) (lf 57727112241161)) (lf 114362968260804) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 8855473077860397006892) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719403) (lf 8191327227616722354196) (lf 3288719403) (lf 3288719403)) (lf 118761551708308) (lf 3227907)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 8191147095726255112234) (lf 12819292327) (lf 12819292327)) (lf 123710025195735) (lf 3522881)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (lf 14161633475) (lf 127558718603460) (lf 3408241))) (node (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104984289447) (lf 7305577262904345001996) (lf 128104984289447) (lf 128104984289447)) (lf 14027448519) (lf 132506722107568)) (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (node (lf 855780697969082534) (lf 8191327230915257237530) (lf 855780697969082534) (lf 855780697969082534)) (lf 122609976631495) (lf 3260687)) (node (node (lf 1279039888305635348) (lf 128658296356966) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 7969903271426765963326) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9371954918371161129118) (lf 3457357)) (node (node (lf 55528894341157) (lf 972865488294707232) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276495052932) (lf 135805324288199) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 102264782405656) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 5682263782215928414216) (lf 1368103) (lf 1368103)) (lf 12175328519692063703115) (lf 132506789404901)) (node (node (lf 3288604689) (lf 8486466136592473571368) (lf 3288604689) (lf 3288604689)) (node (lf 129204227498147) (lf 7969759128750899150860) (lf 129204227498147) (lf 129204227498147)) (lf 1080978823360118928) (lf 2023543)) (node (node (lf 117659959230610) (lf 125356540198966) (lf 117659959230610) (lf 117659959230610)) (node (lf 1080961228892078224) (lf 7969930276531855818784) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 123159866687640) (lf 3408169)) (node (node (lf 1302683) (lf 8634112170965712289876) (lf 1302683) (lf 1302683)) (lf 96114251522628260181950494) (lf 123709555343520) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 6641602571436743295004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981531660455) (lf 6272640657369000624136) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1053962173398212802) (lf 15772434634)) (node (node (lf 1220755) (lf 116559775957036) (lf 1220755) (lf 1220755)) (node (lf 1351104630041640972) (lf 6493974571253223391252) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698569923) (lf 69826438225983)) (node (node (lf 88520954912905) (lf 126456320278586) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187605) (lf 8191291207615796346916) (lf 3557187605) (lf 3557187605)) (lf 53332690034775) (lf 3277113)) (node (node (lf 88521223381137) (lf 139652339056726) (lf 88521223381137) (lf 88521223381137)) (lf 175926021586976) (lf 8634112179769926238370) (lf 3342697))) (node (node (node (lf 9887652997286160605188) (lf 116558702215196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 2751766537) (lf 8191327221019652587528) (lf 2751766537) (lf 2751766537)) (lf 114362968211596) (lf 1974385)) (node (node (lf 46732801122309) (lf 139649520484396) (lf 46732801122309) (lf 46732801122309)) (node (lf 3154468903) (lf 6125039693076896153626) (lf 3154468903) (lf 3154468903)) (lf 1761367) (lf 3350935)) (node (node (lf 120409073901723) (lf 1753174) (lf 120409073901723) (lf 120409073901723)) (node (lf 450613) (lf 8191327239711350259754) (lf 450613) (lf 450613)) (lf 140202833862871) (lf 3162439)) (node (node (lf 12013838499) (lf 128658296356966) (lf 12013838499) (lf 12013838499)) (lf 55531042086981) (lf 127558718357668) (lf 3359091))) (node (node (node (lf 647199) (lf 94569274638376) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 8191020978444014092300) (lf 128104447385737) (lf 128104447385737)) (lf 14966972615) (lf 974947)) (node (node (lf 7822122132367603810436) (lf 128654940913716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 6493992592248802672672) (lf 62125695672361) (lf 62125695672361)) (lf 14967038151) (lf 3293461)) (node (node (lf 88521223397525) (lf 139653681234026) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 8191327250706466537534) (lf 105015911276699) (lf 105015911276699)) (lf 53332690018385) (lf 3244369)) (node (node (lf 95119098552483) (lf 972881980969123902) (lf 95119098552483) (lf 95119098552483)) (lf 1468220762757849154) (lf 1108013067185963206) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 127551201460328) (lf 95119098552453) (lf 95119098552453)) (lf 127008023044291) (lf 1108012517094375590)) (node (node (lf 1695889) (lf 112161460944936) (lf 1695889) (lf 1695889)) (node (lf 1044928033423917192) (lf 7969687071156861091852) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 101553901350691461298487312) (lf 13651122103079349665842)) (node (node (lf 10671562899) (lf 102266795671606) (lf 10671562899) (lf 10671562899)) (node (lf 132503030849709) (lf 7969759139746015428640) (lf 132503030849709) (lf 132503030849709)) (lf 53332287348821) (lf 3440925)) (node (node (lf 1302559) (lf 119860458373196) (lf 1302559) (lf 1302559)) (node (lf 1532061) (lf 8191327257303536304202) (lf 1532061) (lf 1532061)) (lf 1585320401457315872) (lf 3490133))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 5903651732698609958920) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 120410282221763) (lf 1080992019110461608)) (node (node (lf 11879456909) (lf 123156577386536) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981860438178) (lf 8560145011103226118156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6107603027) (lf 7986798647)) (node (node (lf 2214797333) (lf 112162668904506) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 7969741127546529169444) (lf 12282405043) (lf 12282405043)) (lf 1558297154224275482) (lf 3309867)) (node (node (lf 14966841503) (lf 128657088397396) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 6913024067) (lf 3514795))) (node (node (node (lf 1188972293469052932) (lf 7527082315773431414812) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 22542605918217) (lf 8560036922513145774088) (lf 22542605918217) (lf 22542605918217)) (lf 44535388872717) (lf 62129856929895)) (node (node (lf 1466515) (lf 8486457131592242069548) (lf 1466515) (lf 1466515)) (node (lf 11611234469) (lf 8191093040436098662420) (lf 11611234469) (lf 11611234469)) (lf 12544308436063486623764) (lf 17114775774)) (node (node (lf 1269787) (lf 125358016593996) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 8560054953404329705510) (lf 12148056213) (lf 12148056213)) (lf 69825498701855) (lf 3506491)) (node (node (lf 8264866511433774596240) (lf 131956025983066) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13356277955) (lf 13134604255219359170596) (lf 3162479))) (node (node (node (lf 112711552868493) (lf 112160655638556) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727649128457) (lf 5903624713299868942348) (lf 57727649128457) (lf 57727649128457)) (lf 7449747535) (lf 1657386792662138960)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 7969732114849716273178) (lf 7449600047) (lf 7449600047)) (lf 14564384979) (lf 3293449)) (node (node (lf 981886983818403986) (lf 1785946) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 335897) (lf 8560145030894435418160) (lf 335897) (lf 335897)) (lf 140202699612367) (lf 3342663)) (node (node (lf 12013887651) (lf 139654083887216) (lf 12013887651) (lf 12013887651)) (lf 125908377247941) (lf 61029942616103) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 8264898033328603856920) (lf 1335429) (lf 1335429)) (node (lf 125905424130181) (lf 6051162634893771505672) (lf 125905424130181) (lf 125905424130181)) (lf 126458200121538) (lf 62129454243881)) (node (node (lf 113261375897744) (lf 126455112319016) (lf 113261375897744) (lf 113261375897744)) (node (lf 58827831877675) (lf 6493974566855176880140) (lf 58827831877675) (lf 58827831877675)) (lf 132506252353743) (lf 1859795)) (node (node (lf 14429905049) (lf 8633995060882726027318) (lf 14429905049) (lf 14429905049)) (node (lf 132503030833297) (lf 8560081971703559094304) (lf 132503030833297) (lf 132503030833297)) (lf 123709622509781) (lf 3227941)) (node (node (lf 4228112411) (lf 128656551526476) (lf 4228112411) (lf 4228112411)) (node (lf 102266662387868) (lf 999917871914795096) (lf 102266662387868) (lf 102266662387868)) (lf 123710025179297) (lf 3359067))) (node (node (node (lf 13221568645) (lf 125354526933016) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 8560009900915381501960) (lf 127005338443943) (lf 127005338443943)) (lf 129206509461699) (lf 131957033566376)) (node (node (lf 14026940553) (lf 131952670539816) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 972854492708667404) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 17114783927)) (node (node (lf 5972893705) (lf 112162668904506) (lf 5972893705) (lf 5972893705)) (node (lf 12282388643) (lf 8560054952304818077732) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 3522861)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (lf 1144019321196232862) (lf 15369789635) (lf 3506533))) (node (node (node (lf 756688309946753156) (lf 98966515908636) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 57727649128487) (lf 7969786148149640167432) (lf 57727649128487) (lf 57727649128487)) (lf 114912724082885) (lf 69826438324327)) (node (node (lf 1220629) (lf 119858310889516) (lf 1220629) (lf 1220629)) (node (lf 11879686285) (lf 8560081965106489327636) (lf 11879686285) (lf 11879686285)) (lf 117112149942421) (lf 140204243140798)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642841255) (lf 8560262118987189125158) (lf 105015642841255) (lf 105015642841255)) (lf 105785658228184424664121374) (lf 3309887)) (node (node (lf 1008894837687255184) (lf 128657893703776) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 13624729795) (lf 128108474425509) (lf 3309935))) (node (node (node (lf 918820095555379332) (lf 119857237147676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 92919941079177) (lf 6493920523659648335884) (lf 92919941079177) (lf 92919941079177)) (lf 7449731143) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 112162266251316) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 8560172040397571784730) (lf 11745452199) (lf 11745452199)) (lf 135804250415303) (lf 3162383)) (node (node (lf 18143888236557) (lf 1835104) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 8560262124484747264048) (lf 32439015923739) (lf 32439015923739)) (lf 9371954918371161194702) (lf 3260747)) (node (node (lf 55528894275619) (lf 855760902866583564) (lf 55528894275619) (lf 55528894275619)) (lf 1026937276964839618) (lf 108203214782563297027211302) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 6863008534118911098904) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 7453115184498247565320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 58829979623499) (lf 1621353597059760168)) (node (node (lf 2214731785) (lf 8412634124301227360296) (lf 2214731785) (lf 2214731785)) (node (lf 96218878664867) (lf 8560027917512914272268) (lf 96218878664867) (lf 96218878664867)) (lf 132506252353681) (lf 958565)) (node (node (lf 14429905055) (lf 119858981978166) (lf 14429905055) (lf 14429905055)) (node (lf 8855234388183685070992) (lf 8191210140623480274976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 123159866687700) (lf 3260711)) (node (node (lf 1319071) (lf 119860995244116) (lf 1319071) (lf 1319071)) (lf 8523341879) (lf 123709958062240) (lf 3539291))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 7969732104954111623176) (lf 127005875364007) (lf 127005875364007)) (lf 1053955576194228418) (lf 1630363545429098538)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055082509) (lf 7969687075554907602964) (lf 26941055082509) (lf 26941055082509)) (lf 14698602707) (lf 1144050110474928310)) (node (node (lf 10805780617) (lf 123157785346106) (lf 10805780617) (lf 10805780617)) (node (lf 6863008549520194945170) (lf 7969849213937586257956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410617757850) (lf 3309873)) (node (node (lf 88521357631641) (lf 126458199326806) (lf 88521357631641) (lf 88521357631641)) (lf 516129) (lf 15504007331) (lf 3178857))) (node (node (node (lf 92369178460297) (lf 100066027552796) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288670245) (lf 8191237149027105013768) (lf 3288670245) (lf 3288670245)) (lf 936861435992506508) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 126455380754476) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 8560262109091584475156) (lf 3288719399) (lf 3288719399)) (lf 972894631594852500) (lf 3252619)) (node (node (lf 120407060603027) (lf 1736788) (lf 120407060603027) (lf 120407060603027)) (node (lf 16577454263) (lf 8560081977201117233194) (lf 16577454263) (lf 16577454263)) (lf 123710025195727) (lf 3547567)) (node (node (lf 2886000675) (lf 128658162139236) (lf 2886000675) (lf 2886000675)) (lf 15235375299) (lf 127558718603428) (lf 3441009))) (node (node (node (lf 253969) (lf 128653330300956) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 7453151215494289850380) (lf 128104447402121) (lf 128104447402121)) (lf 14966989007) (lf 16174940336)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 8560262112390119358490) (lf 1450033) (lf 1450033)) (lf 14967038163) (lf 3293455)) (node (node (lf 1279039888305635340) (lf 1884262) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 7969930293024530235454) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9371954918370892693662) (lf 3490125)) (node (node (lf 55528357404677) (lf 972870985852846122) (lf 55528357404677) (lf 55528357404677)) (lf 8412670172895966150788) (lf 128108608413863) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 9371783742546483036184) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012546469922) (lf 5903624711100845686792) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 12175328519692063694914) (lf 128108608659625)) (node (node (lf 5436088337) (lf 117659019165736) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 8560054939110678544396) (lf 129204361715875) (lf 129204361715875)) (lf 1080987069898670224) (lf 8523800679)) (node (node (lf 117659959279768) (lf 126456051843126) (lf 117659959279768) (lf 117659959279768)) (node (lf 1466419) (lf 8191327234213792120864) (lf 1466419) (lf 1466419)) (lf 123159866671256) (lf 3162411)) (node (node (lf 12819095707) (lf 8855473099850629562452) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 1859683) (lf 3342687))) (node (node (node (lf 1122313) (lf 7527046286976412385308) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652258) (lf 6494001586253917896712) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1679437) (lf 15772434602)) (node (node (lf 10403094675) (lf 126455380754476) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510409228) (lf 7010483405318030360596) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14698569875) (lf 1720444884563640414)) (node (node (lf 119307817394325) (lf 128655343566906) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557072917) (lf 8191327236412815376420) (lf 3557072917) (lf 3557072917)) (lf 69825498701915) (lf 3309881)) (node (node (lf 123705863938201) (lf 123159932829786) (lf 123705863938201) (lf 123705863938201)) (lf 1597507) (lf 1876069) (lf 3359083))) (node (node (node (lf 9887797112474236461060) (lf 123155772080156) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7046766629) (lf 8560262102494514708488) (lf 7046766629) (lf 7046766629)) (lf 1695823) (lf 62129856913489)) (node (node (lf 83417800140907063963435012) (lf 100067638165556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 6493974574551758274586) (lf 4228243499) (lf 4228243499)) (lf 48934106587207) (lf 3482023)) (node (node (lf 120409073868947) (lf 125358956118106) (lf 120409073868947) (lf 120409073868947)) (node (lf 450601) (lf 972870985383084074) (lf 450601) (lf 450601)) (lf 140202833862863) (lf 3211591)) (node (node (lf 15235063971) (lf 131956831289446) (lf 15235063971) (lf 15235063971)) (lf 11953940561512599404548) (lf 1892455) (lf 3424627))) (node (node (node (lf 647215) (lf 8264916056523206393896) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 8559955859918876213260) (lf 128104984289417) (lf 128104984289417)) (lf 1712209) (lf 974899)) (node (node (lf 7822230220957885309074) (lf 131953475846196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7583703085) (lf 7969732118148251156512) (lf 7583703085) (lf 7583703085)) (lf 16577716439) (lf 3195163)) (node (node (lf 10805813403) (lf 1966192) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 8560289153779092930622) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018337) (lf 3293521)) (node (node (lf 99517145063587) (lf 104461457276990) (lf 99517145063587) (lf 99517145063587)) (lf 1468229558850871362) (lf 1108013067185963174) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 6198808653873847435288) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 5460866824533992112136) (lf 125905692598437) (lf 125905692598437)) (lf 127008023109831) (lf 1908841)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (node (lf 1044931881915957384) (lf 8559982881516640485388) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12396716473473078771728) (lf 2023651)) (node (node (lf 12282175635) (lf 126456051843126) (lf 12282175635) (lf 12282175635)) (node (lf 132503030849705) (lf 8560054950105794822176) (lf 132503030849705) (lf 132503030849705)) (lf 48934106603545) (lf 3473693)) (node (node (lf 2214846491) (lf 123158993305676) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 972888577569128522) (lf 1482925) (lf 1482925)) (lf 1585320401457250336) (lf 3539285))) (node (node (node (lf 9463472261) (lf 8486484142194890063896) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 6051252706886319079432) (lf 100616656707747) (lf 100616656707747)) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 14026940557) (lf 125355600674856) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064430763) (lf 7453376395475658784780) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6107619411) (lf 7986667575)) (node (node (lf 1677893641) (lf 116560715481146) (lf 1677893641) (lf 1677893641)) (node (lf 12148170915) (lf 8560036937906308562980) (lf 12148170915) (lf 12148170915)) (lf 1558295504352788506) (lf 3326251)) (node (node (lf 1318945) (lf 9371999948313946046548) (lf 1318945) (lf 1318945)) (lf 860289795624386718) (lf 6913024035) (lf 3375461))) (node (node (node (lf 1188972293469110281) (lf 8264952078723155656732) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 57727112241189) (lf 747672312316477448) (lf 57727112241189) (lf 57727112241189)) (lf 1495239061920104516) (lf 69826572574827)) (node (node (lf 1728659) (lf 116559775957036) (lf 1728659) (lf 1728659)) (node (lf 11611234445) (lf 6494001592850987663380) (lf 11611234445) (lf 11611234445)) (lf 12544308434414017740820) (lf 17114775742)) (node (node (lf 32437673631771) (lf 126457528238156) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517749035156) (lf 7969786164642314584102) (lf 99517749035156) (lf 99517749035156)) (lf 69825364451415) (lf 3522875)) (node (node (lf 1008894837821505688) (lf 139652607492186) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 13624713411) (lf 13134604253569890156580) (lf 3244399))) (node (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766601) (lf 6051198665889813790732) (lf 7046766601) (lf 7046766601)) (lf 5302214727) (lf 1657386792662138928)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 6494019610548032061466) (lf 11879702699) (lf 11879702699)) (lf 122610110881991) (lf 3326217)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1405152774043533336) (lf 8560172052492199690288) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 140202699612319) (lf 3162443)) (node (node (lf 15235113123) (lf 666609718516678668) (lf 15235113123) (lf 15235113123)) (lf 117111747289221) (lf 65428391780423) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 6124949611188743929864) (lf 125905692565637) (lf 125905692565637)) (lf 126458200178887) (lf 62129454227497)) (node (node (lf 1187857) (lf 128654135607336) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 7010483400919983849484) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 132506252353741) (lf 1859763)) (node (node (lf 12282224787) (lf 112162400469046) (lf 12282224787) (lf 12282224787)) (node (lf 132503030800529) (lf 792721502729797664) (lf 132503030800529) (lf 132503030800529)) (lf 119311441764505) (lf 3162407)) (node (node (lf 6375596059) (lf 131955086458956) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1044953868188581976) (lf 1564735) (lf 1564735)) (lf 123710025113761) (lf 3391835))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 6125057697579801018376) (lf 127005875314855) (lf 127005875314855)) (lf 129207314800843) (lf 1925227)) (node (node (lf 11879587985) (lf 139649252048936) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 1044912086746726412) (lf 26941055131685) (lf 26941055131685)) (lf 14698586323) (lf 16577781975)) (node (node (lf 10805780629) (lf 116560715481146) (lf 10805780629) (lf 10805780629)) (node (lf 12282388627) (lf 7969786163542802956324) (lf 12282388627) (lf 12282388627)) (lf 122060489244874) (lf 3178801)) (node (node (lf 53328528777233) (lf 119861129461846) (lf 53328528777233) (lf 53328528777233)) (lf 1144019320927797406) (lf 15369789603) (lf 3539301))) (node (node (node (lf 83572548509828) (lf 7527091322972686172188) (lf 83572548509828) (lf 83572548509828)) (node (lf 2751782921) (lf 8191147077034557440008) (lf 2751782921) (lf 2751782921)) (lf 112713566560397) (lf 69826438324303)) (node (node (lf 46732801122323) (lf 123156845821996) (lf 46732801122323) (lf 46732801122323)) (node (lf 792728653582860428) (lf 7969849205141493235732) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311307415701) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819292339) (lf 1044926380397887526) (lf 12819292339) (lf 12819292339)) (lf 105785658228184424395685918) (lf 3350935)) (node (node (lf 1335331) (lf 131956428636256) (lf 1335331) (lf 1335331)) (lf 14161600707) (lf 125909316706469) (lf 3342703))) (node (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128104447402149) (lf 7010429357724455305228) (lf 128104447402149) (lf 128104447402149)) (lf 7449862223) (lf 16175136976)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226795) (lf 8560199061995336056858) (lf 12819226795) (lf 12819226795)) (lf 14564384967) (lf 3211535)) (node (node (lf 15944730714125) (lf 128658162139236) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 8560289146082511536176) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 8265145767599913156766) (lf 3342667)) (node (node (lf 55528357437477) (lf 720660610626617370) (lf 55528357437477) (lf 55528357437477)) (lf 954875284410613892) (lf 128108608643271) (lf 3391869)))) (node (node (node (node (lf 106663500726404) (lf 100065759117336) (lf 106663500726404) (lf 106663500726404)) (node (lf 8412526037914533249156) (lf 7674476113383164837896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12175256455500821782594) (lf 1621357445551800360)) (node (node (lf 3288473609) (lf 112161460944936) (lf 3288473609) (lf 3288473609)) (node (lf 129204361732267) (lf 6494001588452941152268) (lf 129204361732267) (lf 129204361732267)) (lf 1080987069898670284) (lf 958549)) (node (node (lf 100066162573458) (lf 123157516910646) (lf 100066162573458) (lf 100066162573458)) (node (lf 1080961229026328720) (lf 7969876233336327274528) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008925627905638552) (lf 3309863)) (node (node (lf 12819112095) (lf 123159530176596) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 123709957996704) (lf 3244383))) (node (node (node (lf 13221666949) (lf 8264898035527627112476) (lf 13221666949) (lf 13221666949)) (node (lf 819750800968704162) (lf 8191093033839028895752) (lf 819750800968704162) (lf 819750800968704162)) (lf 1053962173398221003) (lf 1630361895557480490)) (node (node (lf 1204243) (lf 7822257251347178405932) (lf 1204243) (lf 1204243)) (node (lf 1351106279510458404) (lf 6125039689778361270292) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430134467) (lf 3113076)) (node (node (lf 14563942553) (lf 125356808634426) (lf 14563942553) (lf 14563942553)) (node (lf 1482805) (lf 8191246171619522560036) (lf 1482805) (lf 1482805)) (lf 999919527894007962) (lf 3424565)) (node (node (lf 123705863954589) (lf 128657222615126) (lf 123705863954589) (lf 123705863954589)) (lf 4228259873) (lf 15772442819) (lf 3228009))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 7674755336560062316552) (lf 26940786647049) (lf 26940786647049)) (lf 114362968260748) (lf 110621361578709332299202606)) (node (node (lf 29139004465157) (lf 128654404042796) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228259887) (lf 8560289130689348747284) (lf 4228259887) (lf 4228259887)) (lf 117112082825364) (lf 3293443)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (node (lf 16577388711) (lf 7969849217236121141290) (lf 16577388711) (lf 16577388711)) (lf 140202833862875) (lf 3178821)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 8338874188302428700867) (lf 1044961022799544484) (lf 3457393))) (node (node (node (lf 385041) (lf 131951865233436) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 7674512144379207122956) (lf 97318121808009) (lf 97318121808009)) (lf 13893198023) (lf 132506722107568)) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719405) (lf 1044919783328120858) (lf 3288719405) (lf 3288719405)) (lf 14430134471) (lf 3326223)) (node (node (lf 1279038238836817932) (lf 139653412798566) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325099) (lf 8191291221909447508030) (lf 12819325099) (lf 12819325099)) (lf 9371950412022486253726) (lf 3178833)) (node (node (lf 55528894275589) (lf 93466340999210) (lf 55528894275589) (lf 55528894275589)) (lf 1026937276964839556) (lf 127008828350631) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794660253730) (lf 6124985639985762959368) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 113813212455107) (lf 132506789404841)) (node (node (lf 5436219409) (lf 8486484150990983086120) (lf 5436219409) (lf 5436219409)) (node (lf 129205167055019) (lf 7969786150348663422988) (lf 129205167055019) (lf 129205167055019)) (lf 1080987069898653840) (lf 8523800663)) (node (node (lf 117659959279762) (lf 128655075131446) (lf 117659959279762) (lf 117659959279762)) (node (lf 3691421747) (lf 8560262115688654241824) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3195179)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 6913040483) (lf 3408225))) (node (node (node (lf 9740061028098951421956) (lf 7822194192156302082076) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384489) (lf 7453232278088559411208) (lf 1384489) (lf 1384489)) (lf 44535388921925) (lf 15772237994)) (node (node (lf 12013707411) (lf 1409068) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292645) (lf 7969714097152671875092) (lf 97318390292645) (lf 97318390292645)) (lf 8043744303020015894674) (lf 1720444884563640382)) (node (node (lf 119307280490633) (lf 131953878499386) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363716796102272647188) (lf 972867686848200740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332690034719) (lf 3359035)) (node (node (lf 123705863938193) (lf 125358956118106) (lf 123705863938193) (lf 123705863938193)) (lf 4765294659) (lf 55531981545509) (lf 3391851))) (node (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57727112224777) (lf 972852293685411848) (lf 57727112224777) (lf 57727112224777)) (lf 5436465227) (lf 62129856913457)) (node (node (lf 83418980840616371656237060) (lf 102266661453876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449468971) (lf 7010483408616565243930) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 3178761)) (node (node (lf 837756402579759250) (lf 126458467762266) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 450585) (lf 1044928579421143082) (lf 450585) (lf 450585)) (lf 140202833862815) (lf 3227975)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 117111747289283) (lf 61029942616163) (lf 3473779))) (node (node (node (lf 1216014783430770704) (lf 94569274638376) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 792726454291169416) (lf 666609718046916620) (lf 792726454291169416) (lf 792726454291169416)) (lf 62128917192781) (lf 811091)) (node (node (lf 7822230218758660702340) (lf 139650057355316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703081) (lf 6494001599448057430048) (lf 7583703081) (lf 7583703081)) (lf 16577650887) (lf 3277083)) (node (node (lf 88521223348365) (lf 2080894) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 1044939574537420862) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332689952801) (lf 3342673)) (node (node (lf 125905424130211) (lf 114357061926992) (lf 125905424130211) (lf 125905424130211)) (lf 1468229559387799623) (lf 1044962122311188646) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p29812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac02747ef8242011a3f4c1190d660d623f3cc3b07f91f96014804e8fbb118c63247d988de320a06ec0b901b91f3e23083fc8b8f1a542e347cd88fe111a19fc699067d132634b84c8898f1a5c26344c58d2e1312261c6970985172634a85c88b871a542e145c58d2a17123e5c7e70fb91ece3f387b28f171f9c3c547a98fce1ea23e2c7f10fdd00263f280088f6f1f943db470d8fca1c323d2c7e918d91b3e3f486ce8ecf1fa43e247558fd21d9a3a9c7550ea51d1e3aa87468e731d5439c472d8eaa1cb2385c7550e151e8e3d287a28f271e943c947858f4a1e123bac7a50ee91c263d287088f871f643e147738fb21dca3d5c7d90f551b4e3fe86d28f7b1ff43de474f8e9e1f3a3ddc74f0f751e763a7879c8eff1d3c3bf479b8f361f323dcc79b0f711cf63cd873c8f331f2c3cc473b8f961cea35bc7f90d6d1fce3fb86b68fdf1fbc35b47ed8fda1ada3f1c7f50d6d1f863f986b68d0b1f8c34247df8fc21a123edc7df0d091b4e3ed868480131b4c00446cf8d9e00225eac3cd17a932b60568bc4979700b45e54cab8d4a2eaa654c5b7002d1cae3ec872a994f028c0e14ca5832a04d408b4c1d826a1bca5f3c01308151d2625a85348e270b840c6836b183a0e6c38987e50e911dbe3a7876e8e2f00ac5f346d780121b5c38b4ca3833e3252650c0bd002d2f1e0158bc6993f06540464c9d83ae0852379c0a9009d01fe379807e993702cc64cc4730119325e2538bb0992b02cc649c4750119324613e8050991f19842414c8d8eb61b7a645c3c318e1234e469807e99130b6c60e47eb8166321a3b4c7eb0ed1321e173808c990b0d2c11246ed80fe1bb43f486df00860004610430d861a0232641c6bb0aa132061a983b097832f042434c7f85d2023263ec64512f531ee22f8c7987860ff2378c6f100fd31de3bb8482984b309403f46f18de231d637180428def1bdc03f4c738d760e6a638c631083931be371877a98db1bb403f4c219842087a635c66d063131a6122801f007d319e010804098cb15fc2434c638cb60c62469c8d304451d2e3e5874a98c319b418a4c5f855a0c42392c79b0e491d960d083588eb3068c27581188e9b1f943ac47018e9e1d92377c74d0f361c02370c6ef00fd037600e809502d6010437080dc98b7024462d4c5d81020c4262dc05b0082316637186e898af0dac1474c55894e14ec2924c3185d60eb23a0c7ff0fe21d02375c7250f361baa165c0a5059630c236cc6d90efd1b5e3cd86d698a70ba411b4c35810230d260ac2e918291e3e3f8878e8deb1bd403f4c5184560d62627c22f06b11be634f85410d8105fe051817e8dc31be43f586e0989b04d40294c4b919a151c4654c498052014a387c0a10e1d1c763f4871c988f07542f48224988b1f9438946e38fca1b8a39fc7fd0e7d1cc6058859103951c7e38f873106011cbe397830097571a1435b8bab0fb5310e36087fb8d6e2eac3fd4c4197421e9a613c685184e1e9a618c03100d530be3f5871e91a730c4389470f804e01aa36dc64711a51b6603f86db0ded1b4638787170da21b6436f8763185d1d7e378807e8dab01fc37686f10da21b5436f875f185f30bc0214c3f877e01fc1fe86f1187b1f943af4c3b8e2e1e6c3b14c3988f215da61bc1d5043d2f7e0148bde978b00ac5e247318fd61cc261ac029009930ce238808c98631f9437847358db21cd2617c00307f905fe0bf8c16983300fc03f8c190dbd1bfe3e586fe985330a43874c2d8fd21c3a37ec7eb0df91d6e3f4875a985701fc37e87eb0ddd309661286f498531fa436f4c278ffa1f6a612c21d18471b6438b47bf8ffe1fc43df4c218e2e01fc36c86f4983f0bbc1534c1d83aa087260dc0c302cd1cbe03f872f18331fa43764c17805e01aa60ac1d7046d304e1788c1183ae08e23ebc6670dbb1b743eb4bbb805a2eea1d5c47d08a50ea61d580870751303e0f081e30d253036031845a981705240b94c098852115a601c1a5075a022c2ba45878d6e161c60187ee980f076c00b47a18b0a1a5c25187a10f061312602c6a10d81300e3f8879e980312b42878bff81da134a3eec7dd0d092ff624986748e0b1c143c1c7e70f051e363c687fd0e052fee3c987a50e892fe63fe878c97ef02bc1884bf597e61a4a39bc7e70e6d2fce00880130b752fc617782a297df0bb41524bed87ca114a24fc42908a5125e24b8085093d2fae005801307dd2fa60ec82ef05490b160ec82c505452f9e055827700992efe1e68bbe97cb11dc1e6843a97c702ec07c41c5810a02240e24be188161abc2044bdf815204ec0274bdd88162f6e2f785f30d252f6634a85c917af1adc3d487e70fe5076e0ed81dd0d252f5623b840897a711e421d41cd816207325e8c0a9032a04d40e14bcf818212fa5e6c45f09092f2e05481cd8282013a0e3c1cd0102071a5e4c08703912f1e055827700a12f1613d8050978702bc18b4bc18eb61fa43bb4bbf88ee10ca5dec20b0bb515c623983c5081515b62b880890ad92eee0568050977311cc2054bb7815a013a5dac47308112ece1088203002d2ec620a8baf8a462eb635b878d17571ff43f64ba983be0a8a5d3c2b7174b1adc39587d90fe92e8e20a852697431ff43fd4b9f8d1a1a242fd4b9d896212cc00b4b9b85fa19aa5ccc32307220dba5cbc1df05da08f25cac53b094e148a5c9c2fd056d) (ReplayFast.packedGroup 6 0x1a3434881e89c7b0aac1c182a49c77074471cc2e3043d38de2408c7598ea1dea3a6c74d0ed538d62fa8dce96032c341258b009c6702240428137039532061788c809c630f1c2194e2f8d5a1b1a295c52b02cd38b660782369c5714840a84c7383220b946394e2987aa1a4a713c12f0231389616d82249c4700dc1f84e21818e13dc08f488186ca0d8c4404e1f87d600d42ec4e1d8aae1b1270dc7e30f8618ca3a2c7450f2614923c8c7c30f21386669784568f1b14943c681749c2f1aa43624e15895a384e35986929c2316842e14e0f832e3692706c42908b135e62ea85d3007235e2705c6b30a010fde32385a107ee18ca704c017173a134c07380e503851fd629e85228f9b1fd43e64e078c8a168c3194e058a2635ca701c03300e51f563d487d49c03168c5d54dff8d521b1a6fec69706460e646654dfb8b3e1a545d54df988fe1fe26fbcda70b0937d65d086be8fbf1f7c3c284c29be714346b2417782ee1ada6f8c5a10b8937be25284c49bdb168414684150c6d37ae256850f09a537a629c86c88ccb1f8c36e86648e871f0c3a14de78fae1f8a6f2c7e30f56170a6f1c7c30c6934b62338d2c9bc316a43494ddb9a8618d256fc7fb0d7d2a3e3f186dd0cd12a0e5418ddb157a05bc5474a8395062b7a6efc53d0a4937762528d56956735542614a83956605c45414ddb82d605b45374dd982de2a426ebc2ed03be08e26eac2e903ae09ac11c4dd38c9a1f143ff8dbe99970a3466541e583ca079c349478f8f1e1e7c2c24dd185a61bd26e7c1d704de08e26bdcd7b071601b26e6c58d0ae9372e23483c30bd210026e4c5e907fd371e6c2843a9b8b0b840c8875e9b8715ec2a74dc1833a0df40af4dbf8d3a1afa6dec0af032e02326ddc0af033202326dcc66d08e6126a6dbc2e7057e36d60ec82a29b67065c6374db1802636745ce80fa9b5f36bc528824f169136be131824904c229126d6c5a10b8d1106220843f14e136ae05880a314ed34a62308d2907fd2b2e16a82d9159536a63188d148e4f1d3c3934c6f85d60e9a62ccc6f0905016e62c805a9b4f1e8c3f94da585de02326d1c63d17c9368601c80169b3f074c159828e9b3b16cc6cdc6b10d25366616981d3055e0a426cbc46d0bc60ff26cac08b010a08e400680509b27066c061811e9aff11dc6bf431b833a0df417783a686270c6c04183129b23126c2cb4d8f8b3e17126c6c4a30a0a1312400c4a31001362e37c8d898b0a361e3d188049003141437c84c50f0620026c2c4b50a61040e05e815e81fb040c00580fc9b07191c35f4d81895e13426bfc3cd08150fde2e187a90f810fb61f6800f07ed35f63f186dd0cd535ee053806e9af30f1c1f74d778d0e17526bac68f0bb135ce25784d29ae312bc26b4d6f87260dca6b6c4af07ca135a6b5c20b068d135625684d485772e9415d4d698fc61f0c31b4d678d1a17542e9803907920fba6b2c4ad09a5358e19283469ac310a429a4d5f87ca17626aec48f0b35356e29c85309ab3140c2c94d57898a35563c287f29aa716ac31d4d51885214ba6a7c7090fe535362d7801682ef1c2c0bb4d4b85de0eb207ac0f509ad35262d785ad002d0c3623e8582860b12bc29741bf860a0c320dbc1bf036e0232684c5131a11351e0d3859685730bf415c4d458d1206743644d438f861f8a381c73f0e0535063108d3f8b56175269ec7ed06421cfc1ba4d3b86420dd269cc1b102e934de23a8495011934d62d086369a671aac3664d31987a1d7a1cdc36b073534be21b843b078e116a678c0b119e134b61e18d2b87fa34a664680429a4f06640588c929a4b008404b826500852aa62d8863a954f2aa42f48aa68ac31584691c4b50a5d34860cd80c302bd318613c8c609a3f02ac0168c9081d7076c01a80eb066a1a4c0ed80170b5a086268ec5d107e1346e25a85530a5d346608b811f09d6050a0bdc0bd032605ec0af4d1782be058c065852e9a2b0abc0e9871e984b0b840c68c249a27136c2a74ca98b7232a2688c5bb0d25343e17583169a1b1ab43624d0b8ab6164a684c0af03850f461e883cf0d25341e1c480fa9a0b1c841f74d03895a1342680c1d118d230a410e4c6b816631aa67fc47b082133f60d0808c80bb006c222804118b2017267dc6e70efe121a67cc1a3022d33de1c5831099070b6c0ea875f0dea31143928c82997732ec2434cf581161262679c51f02a133c62c781c899df06941d3414d86d606340a64ced85d6069464a4ceb8b0212020fcc0ab009d008e01181f899d31d3c38c4ce78176047a672c5dd0815338e015805083f30acc0fc4ce18e420fca66fc00b009d332e665836e99bb0f142044cdb8692088a66cc355069e1a4a66bc2d50bca197c3294cd388f6334a66ac5ab0c81334e27d840e99a30c841b746278cb6189a667c44500b9333627d840899971cfc3f644e7878a139c2044cc9878a0fba663c01507e133160ed821498ef1e9463b4cc38e8e1a12660c6410b5616e410c4cbf878a1042641c21d19060a4a65ec1db043132ee2bc81ca99730efc1fe4cb78d561b1265ac7530d6d1c7e169871f052106060c0806a99672f5c2e34cb197f2148a657c0a100a1320e1a48c6d86d20e9a632c3c507e11c861e583c90d251c36355855b0d8907e60e9833d052207e438687208ffb1fec35e47f98fe61e8c2c147f7888e1fd63ba87f28fe3)) (q (ReplayFast.packedGroup 6 0x5de1c2817710ea0e0c1c281770d2e3bfc209883d1e4610d42388f3710f23cfc439483d87060e140bb883d082621946e18870907b1a5c209883d108220fc78e4f47908a21246e1c3db0d2e1fcc3f08dc30eea1ea422582b315c105de1c18f35070605dc20988d7131a01644b78f458d2e0f6c7924e2987a638a20bbc3831e6a05da7a1c8db1e6223527a0c99113163cfe3f187c31e613cde30d8f0b0bfe19cc7408c1482ef3cdc1c181769e7b12840a2853082ef3cf434b87f30f0a1dd435b870b01b2104c79f80591e7605dc2248179028a11f40d385310b2e1284262858113913cfe34b87e30f861adc39c8eff08262644798898903e63bd419f8607063e19bc238843507aa262c48786b10bf53cf620988c311a23cee34b8f3987b63c7279bc38311ca3cd67918f3308693c8e00a800f1e453cce045808508e23c24337862106213cc62d1864d0c653c762d087f30fc21dd43d48f1c91cb104c47285a10d2e1fcc3f087750f5223b41ed8f1d888e3c742e14f2f81660c42796c7bf0c653cae3d48ae09e531ac47484f278d6e016438581789e4b1fcc3ba844a9e470f541e385d90ba618841094f2187de176278fcf1f067d245e1ad89169e3f1a0c263406d814e01b278ec47d1e37181c3374f198f0a1322787c6b11e1e140278bc3d50b753c5623e85929e270d6c4874f119c163c3e086851c9e1b05146c24f0b8b52186c2ea4f0988e219d20aec4bd02ba14c2783c1eb17b11e862a087a09aab35542644f0587b6130a781c32b1b393c062a08df69dff0f3423b84349dfb23dc75188fa9df70d6c4894ef986b6245277bc84d11e606c429e8df69deb1684779cbd70b89386e2d08e1a9de324f443a814913853bbe35586929ddb04e413f4eeb8cea0c2c3144ee988e2164a773c62305013b9629d8df69dc71a7c2a38c429dc310ec238845a9d37005c07c8e9a9dbf0d8c4164ca189a2134c1e38ca081eb0f9c07a4edd8d2a23da5fdc17b0b290dd65fd83749db706741d64ed986c620d276bc5d30bb2081c31541b5836a023276ac22f0bfd3b4e1ea843a9da30e7435686cc9d9f1aa42d486049d9b1e143d64ecb8d521812764c6b106b13b1e4f18bad13853b166a781789d87167c3048de49d8335542634bad975a3afa4d1c69d0c921af24cdc9a30c92266a4cec6470c9a267275fc4a50fe93af65e786928667005c1998ebb89721a4a75cc03907e53ade04f8c769d6b32d41dd49a18c8a2682759c393126d362e2a08505072606c46c54eb188121812401c35b12351afe3e188030d7d3abe1f4820f841e1762756c7cb0f813aae34b88ee9d5319246df4ea787d2116a752c1b10b113a8e34a8dc29c6f06c40b94e2b83be0bb41554abd95760ecc55e4dcd8a0a256a6e1c5a11ad105de34b80d902ed347604c8e369a3300e468e4b018346346257fcaff160134a62318dc28737026469442dd85ba0e6a3f2c0ad0fc937260c78e2a9b7b11b46e44ccf8126333a6dcc0b31b71322e1758dbc98e306646e64c618166318202ec09300b9315e16e8c568fbb02743ee4c5b88d231c2623c46719151f660c887d882470b7c62340dd8246037200dc01b18b539e601c8e78882f117c20b4e6d828239b2733c19f1ccd395e0cf8e56858702941614e27832a389a640c1a119013a863048d8e980b0e546024d7b814e35ea678c19919e132460558c908a57067c2954e5f8be2397a72ac2ef1ca932be0138cae97530bb45d44e9f8062086274ec437086a12bc74dc3c709ad071609b81c49d3317a4368415782ae14ca273c47b09cd3a5e23f85829d2b1a643f14e9382ae39d2748c32b06b13a3e1c78e2e9a570ba411d418181460602110cd2b044130a61118c29007d30561358c1499cf0474673814280e3029c03846d19a561b42746c1d104860872712c1d51c4937662b18d8495c30f6c6d64a85950a37645704e8b8d461a7c4ef4e89816602bc2cc4e8793b2275447b89bf131226cc34c8547192d3a167418c7d12ed3a0e324864712e53a0635885a90bf51836449860d12e939fe4cf83db13151f56304897480b7006c02d45c98b921f54333452b819614aa73ec1d105c2087273dc029017604c407d483f907a21041ed883e9cf309e415f85d11cef076410a4e75895e14c2739c19f020539c634987211cdf16d400b4417878210fc20b4bef83be2fba048c2e10696234a02dc09100b600fa736c0a900a939ae0948095007d39a61d68d0d074d399e23c852d0ae539962db84270c7533de0578cf70385007600e8097007d398e0d083ae9cc3075c11e4e5f8d0e1a341398c0f1cbb0ba411c42c38586396e019806a9cb3141c28489969c8700b40274e398156390a6d3c5e91c7128960e88a248b13369c2c44e578a5a058272ac3770589394e25f8692950b05c40b58a849ca3144c0e14e4f8d1a18f2726c5d31c971a3426b44858db21212724c28d1731391e0ea8c20986f0b6c61b4d01848a340252bcc45043d28961208e40942f295c2218a16943b18b43158a1b8b521762301c59f0b8517fe30186870bfd282e214863a9413282450e8a0702da286a504ca09141605bc5124a0982e205ac5044d2b800e000469544c38946130a515c241048a2932514ca29049a28aa57fc25304ca2bfa510cacd1442094c5634e45842e0e1c10a4e4384fa0152720c2d518411b46368821e9c7f) (ReplayFast.packedGroup 6 0x514209815d0dd7353c71b415d8d3203446a1815c82e718842ed415d9e2620ea0adc5af03fe175206bc48f0b2e05fc22d40d18b52186c2e9405f81aa3a4c1c184af02ba14c40ad817301a2210443184131d2612bc298815b1a1210f40a2836912da1a643f087f31c363a8c3d4870905be34e471b80cd01ae134c26b850307b23a946d6809303e6367c375805e90830354749886301aa12bc749815d0a62056c72880d1070605cc209896d0d3212bc2988145110e1fcc3e28ea31da21c243a886cb071e11240bac35b1169034606a8e93070612bc0ae853102b605cc34c88d102ea034424785930a263b7a068ce9310e21a642578531028a27243f981b10e1238dc06680d109a621042818df70a823c4c4ec417590e2051472889891e1e27220b9c14508263b744588f291a12213447b8edd11ea1f843f98efd03621ea4384817302ea033415984d707b236b2794c84d028a394447688f51e1f01643f987091a713b1e35786929c4713446b983c71c45342624786750b2e34242c94e5199ce10d400a800f1d36144c6504ce7810a11c42cb8e510b252eb61ec80cd09ad221e34c87f30f461c243f087a9036238dc06680d109a6135c28183d90b0a25fc2a08841067a36b2420c82d0a1e26ca41dc9d11e62272a3e0c6b11ce11ece3e087b30bd505de2578039006a135a06ac0d502ee26923dfc64d1e621efc6df4177907605dc06a884082ef05dc5d68ce702ee3b1c42780d5107626b434c84131c3619344cf88870cdd3b1e06a883b02ee1a645f28413132a26b44cb853d063e1fcc3f6899f0f262e845ca87f5180a264c2508f0f1225339e06a8998910f1a64303861f1dea07c4443483b81aa23ba18fcf310f7e2b0206ac177063e213c06a83830b2e3afc34b883a92ef1294485c4a3135d20ee365838f1e120bd435b87530b2e069c1dd43a187063cd218fc17701aa0c7c1c1839f0d8a1aac41d439f88760f1c365839f074202342498675014a116a41dced101160214044848b1e1219bc188838504fa072428a8ce6863f05dc06a84370872004c76880890d8a1aac08f41018bf6181430f823681ab040418f883b02ee213c4e184a50d2e23ec43a8597037a1fcc2c988310f0a140c06a84c490770c7c0bb841312f6270c4bb89cc863f05dc5d68177063e213c0808383121620ea427c471109d242e2cb85930a0619bc3038697107e06f445f8f4112160354416483f90863d04438483b87060c7c0bb84131076123c2cb8ebf01160214784866f0d2e23dc188861f107e386a75fc43b1e7234ba41dc3830202104c1c28f4710750c7e0bb831f175b0e0c7994ac18c9a1a7435e490d894a2aca423c22f1e510c7e1c1810102ee104c5608847121a0c7a19dc33b1755243634b87ed17f23afc1c2886e863f2f942098697119a0c7c0f98e1b1dea2434326860713820d6c2ff822f1229211e4798977070a211a560c38510f125de34b8bac921b0d84450410182ee0e0c7998100909f123c21b4101820205dc1c188e901b21a5c20988d713aa270c48684a50fc23b1c4c68783139a213c26248e587b63b02460c05902f104061c181771e663cec1c188eb01b21a5c0bb81011182123c2c9850312161f843d488e5117d242e34b8ddd137d230634b84130fda2fe44b68ebf12c90c7e34b89c9175a26fa080cf3b070623ac0bb89d901b205a434b8be50826386c3f087371e8a10ec00a8013001e0f4c0808219118222fc0f9833f15820c7418f85e3121636744bb48c18d2e3bd40f988c09e8b122c33788db0c0e3d060f98ef49e7b028c0354f3b82ee10dc21c83831e461a5c3f687bd08e2021404584130cde3c24188861f1e823cec4ec8f3113a53ce600781809e673c8c799843a9e331ee43b147ad9e321eb279bc5410d793c7634486c882ef3c4c0bb48e583e62392789c6cb0d8a1a241bc85309a9b176c2ea83e91a9905de0bb89549bc3188433b4853836616220bbc38510c605dc429848f0b2e164c0b48de11e2604dc28c4f139b0a14440ad81c29bc302bc33a485391d6214c4b680d906b63c4c2818dcd12120cac6f04f1383621a5c35b87f30e161e140b98f3d09893c361f480169bc312d470586b31bc235fa77dc51d021a14526acc08703852ace34b8ab290a7214c48cc38510c523962d08f1b0b89214e4bc838302ee23ac06c869710a623943f08737117e07cc19f831f1211239642988029167123c2cb485390a61a5c35b870b0fc21e0c39b80d9117e07cc77a833f0c0e1a0c33784c5091e25b471b8f0d1b99214e06c86970842104c3f086b70fc61e0c38587c306c2276479888a713a6214c30f822f0d62123c33b8e911916165a429c9c91b1a38dc78689b2909f123c6ac484b891e164a424c48f0cdd21161878307011920fe47f864d11f111260d88d3905620eea0bbc38302ee3cd4224883f10833b4477d483f87063cd4477844982ee0e147688449107e21041ad88529083104c768838510e23cec1ad884e907f1a5c1c28413108a212c79c8848889305dc7688383089220fc209884111ca0d6c459890d80b23d12472c35b121921061ad8918907f05dc2248ed10826200c79d8f12889323944744177870a05dc4338177134a0e0c79a81770706112241ec03100e5112647786990826231c3f987750d6e1cb44cc81f31dea181c4c0805908920af423e82f50ce5))) (q (q (ReplayFast.packedGroup 6 0x3ece449836111d53ec63588f990d253ebe34b8fa49f5b1ef431a4fa39f4626b27d5c393125d3ea606386929f4f020c04083ac9f4b0e4c6e94fa39b9a26ea7d0c955019a355634b8d549f3f237c14688fa9f3b278c14689409d771acc75d4f9b864e0ca400b4f99865a3e62278c4f109ca1a4a7ccc32f002d3e5e23a84988d7b1af4361869d072624ea7bfcf7f06b13e562a089ae9cb339644aa474187261b043a083729eff0bbc7bf4f93927a193449d44b98d6612e4197869281cf2e7400b80e709a53e4634883589a7b1a6469e4f8f91d63e361ad89089f172e644974f8992662e6448a4f8791e6151c4784e2387660ed4585481d87222072440c03707de03fc19287209027204c4408e229e733ce44894f85872a0e4c4824daf82a614d20e5cdaf04ce098c1288a3c817f02fc06086928377021404481ca836b06ec0da4f83832e0eb27c0c3591eff06841d64f7d82ce060a306c60d12f93dee1c98ea89ef312f42984f77897610d27bac955103e141c4ad4d2f935220cc28389b8883f115c697841f17a53dce2528ef89ee31abc2fe4cf999f21402766c48d0aed2e8e7668ba2902722044094ed99db223fa7b7c62d0bf53db61e2840c9ed716843194f69850e1fc41404f6787b6252a353c5a10d4d3be677c87ec9ecb02142bb4f638ff63aa2613cc271d413d861ed89429ebf129425389928ccf182432286669ebb1244244808c8f231e445d141018d2a04027adc6af0d2639be2d98e6e9eb307c400b4f5787be135a7aac4ad09ae3d4601c83f1002a0852738c6af1ce12eb60668f5091bb2eb446e4f538a721b127a8c3d909b13d0e0fe8209002d12de25b8d9c97273d0c5c94ef59c2e19c4676866e8ad315a436246678d2a1f143f68ef50fa61ef433382af1e893d3e04f866105b21cba7a6c1f311953cae34a8f2a9e730d7c4114ecd9e7236b2570cecd15c137d63d58dac996332c43d347d19bea1f426c4c7a91d412e566c486c08f1f14243c78b949e9711fc2c44f4987b2171a7a3c6470d3e1ff235fc6bf1e8b168431a46db8c9a1b6a7a1cdf10e5a1eba6f1c7e30b42378a7a0c7910c653cae79587e08d4f1a9c5d54f3b8d2a3d0279ccbf90f4d3cd61e884109e671a5477a4f29810a15d278dc08909313c4e25b8bb290a71a5c28588528757104c1d54a8f85fa2a3a787c4b70d253bf61da8c429bcf0bf46f34ef997f2149277bc54113453b8620a8e0692b31a744ac4edf85fa199a3abc47908691b3e367875707b9175e2d485d69dab14e470b4ebf894a2e8a753c00d002a0fba141c02d0505366e2d48d9a9bbf12946ef4e9b8c4208342ed4e599cb2207a749c5af03fe1762743c0671d4d3966285896c9ca30bec15b4e4d91d60d8c40f4e2386c2203a705c4790ae937362518ab29b3f25b46e689549a8725b46e688231cb2264a684c4090bfd339e2d186450c692376409835f11b91fd626887f509ad325e28d84d0989f204428488ca96ef12b47774b15810a15ba588cb1116ee160458a4b118afa15ec5884b7596262dd42bf8b7a975b0d6c1b18816922f3b8422c484f8fda2fe45d1483f878e10d2401c6b1045e16a430e85fc863f105418f47a18d62313a383c5050f4110de0f98bd887430f1c21c439f8362161202fc05f12f105d6183827e820307cc1d040f997ae384206ac2e90ce1017e06a805f0e0e23ac02f80f902023b4421c843708e20e0c79188030cde181c34c8f4102e9040602f80f908720f1c1ea83d3002a10dc0458be508260e7c47988ed11ea23fc29e831f11f2034478181011dba1abc64b88f0873f0e0c1cf483b8e6e1a0419f439f870a017c07c80d508723c8c00a843701161a641e383d3001e004c2388085082619bc3f186751d36134430387c30622143c30f8e871e823d0a07cc05f082603e447988f5073e0e0c7998edd0fda2fe45ca86c50d5623c21cfc38301f223d402f838511e623fc29e8be508263ccc76e8ef70f8a1fb428187ff17f230145ca852311ba23c42508e0a81f3017c07c838507063ccc76888030d321f143a8839f0d96122c784838f0cde0bd4303883f1e82233c0d883ba81f30e1407c47f581da146a0f8c6b10b6a1a4a07cc0d500be1fd41c1869908261f8c3e180f9096210ec0458085091619bc33a860706223d0430f8f4281f31a643f68bf90fc21ea43e2879f0b4207c407c83d9089a213a07cc41309a2135c77c8917172a2eb4281847d08e210ec009800f01f2143c2c1853d137507c620986990fc61f0c3f087a90b422f9441d83d90b8636b430381f303e23d0c76a887e90770cac26884d70a0620ec5d6c45b0cea26c601780a500d520ee3f68bf90fc61f0c209847d08e210ec1ea8d9d1c2a20ec752886d172a21a23fac3830fe923de2a3853d13611fd634c805f17ca104c79989bf13b22724438853d03621f143f68df70ffe2fe42818c050fea2e5448d84a11c1626ca443c6af0a35210634686891081213e78d85c28e0f0e14383484d81da3932420c2330c091c1e1c1884f0b2e3afc0448ce687431f840aec7370f520cfc5d685c681af12bc711405f80be0e8402f80d5095e14c40a28e9308260f9426b80d1019a057442688f90706035c47a8e370e0e1f0c7988f1311fd057606a805f07061a641f280d11d26104c0ae88730fda1ef47988f1310f105761f284af09ae035c34c80cd0a62) (ReplayFast.packedGroup 6 0xdc5f580fa966b06ac3824b2b9c2e37fc30d8ced0ce12c6e01b83ee95cb10fc58d4a5380960232499c6210ba923ee28984d291bb0bf41dd4705894a034c2628705181521362ab8596884300cc01b818281d718f45d4860480370e24705862100362124075431f863e020c183804f05110c7e11e9001061e0a02084cf991d7503ae726801b1c16188407583e5109903ae705801b01ce18840ad80eb0ba61a342d684211c16188407585d30b5a0e140ad801b01ce005c46e8107021225fc2b6851507520c7a210c0171ef2055429a8109020a10842ba48f7867a3e7a46ec1091b3d0d8e0868f8e81d7382c310801b07c20e140ad80e7002e03ac1ec81090a2a367c083856d07523e8c18fc8f71f0a2dea075c4bd02aa14d4226866e81cf0fa474d401b8716382c310815b0036402c19a80eb063e005c0738f790b1619ba18fce0b01d618840ad801b20160cd457288dd1db2294c18f85a90ab10c7e1c2862112660d8c7c388f311f223ec18f88ec86c71a641b1881b105e3e944184ae58a26039a529c0eb1c1618840ad801b20160cd428680e6926716ac52985d48ab31ac40dbc22f0bf90286050806e81d7382c310801b01d6056c1c282a9036e19c418390071ef90cd62d683e30ba506de00d8e0b0c42237460080ed1ee2402c0ad8671061e01bc7f89009011238cc704415382720a12075ce0b0036402c310815b0b56174c1f180eb02a6354c093842f1fb63de4087857482a7006c70580eb0c4216ac2e983e32016056c46e80e7002e03b46008d531ef205542178c710aea060c040806e81d718842d585d5070a294a00dce0b0c42056c6b3801b01a23c2c664820d01d619c446e830f060e09dc0378ff302663fea075c3ef078a2fac1c283351ce203ac3398f1b023d03fe47b897e81d709ac2ff40b986423ab2011ce2316c20ee4589401b9c1618843388e0b0c42006c05c838501d60bd4187830700de3df45f5802301fe382c31080b9070a03ac00d830f060e3df45f5806f1ff204cc0a94023822a0234086848d0ab23b642cb81a71d56008a07fc0ff0a3206da075c0eb1c1606ee310867081d7382c31080b911ba0e1400d8ac31ace0c3c183827700de3fec0708ff30a221ad407540b99c161884338897f1c16188405c8307070a359c1878f7d17d6056c00d812707de0f140dd8eab15ca14bc29c893295cb3aac47b89339f823efa0ddcfeb1e2102e6705862100360c1c18780b9070a359c0ad81bb15ca174c2d6893295cb2fac1f78127066a1c847f786b49587176c2ea85ad07dd24ce7da8016837725fc499896c8173382c3108fdc8037382c310815b0016083474d8033005a00dc142828905d208f4187801b070a3fdc0db85190cde016e24681150119008e49587c507261d441dd401b9c1618840ad820d1d3600b4144828505d208f41a4830f0baa16ac5f780370066002c6b3823f02d20e1477d81bb024204340a18d9f036a32043378f9708e205f405c897f16e6006c7dd802314be2ab4159805a80470b9435d86311556008c56940b995ca2b0c59a8f9516562cf40c780b8a0170fac74d50099b26060a7bec5db0ba609ac7be500787d60f8c7058f99200a0f8c1f5801701ce041c089851aa00b16bc0ff9003844e07a2800c04f05093ffe1ac8ffd82160eb27fdc1bd0306050c2888d92994704fc14341b7860e18846518ff5036d3fe61838ff282a706f40a94ff7837a00dc0a9c1830216054c0b34ff5891a19ba651c59b0b2a328c0c14ff3837a166c2ca81a31a6d20561c9881482a7054c046848d0aaa165a7eec5ab1af2354a664c6211e1616a41178fdd041a33227f6c1a5075906ee7f88fed03753fc624c866e9fdf14bc29a8561033e02327f6cfeb0cde14bc23884989fbb1ac43004f95966a3f7459f4f81895e12cc0b34f7d8d1e1a1c7c041bb811206ec7be40ff806e03fa47bc8f71f2a26f27f5cf970cdd3f162d78fc49e1f1acc7874fe981da06f42898595030614ac2694fe7999626da7f2c3251b3935be1468d6e9fc73f4c33a4fe1851a0ada7e7c5531b091efe20a87be9e132b3c7844f7187c612c426b46c18cfa1b02529cfd11b6e294a54fcba91ee12a6e2ec80371f9e3c82549ca9316a22a7c1598b2e95272a4c15782b515352a4e54982b116552dce5b98b849fbf0e4c1b84fdd8d762cf27edcf991c252e1e23a857496e72e1c35d8b729fb31a242fe4f718bfe3dc45ea4f7982aa3de27ebc2e7054d384e25a8e129fab3dc46844acf81162b3a7e9c2e70c793c8e17382a29e37020478d4ccf8336046262ec08718b92d5e7d382eb06212b3e0428310804b00946674aa383b20aa2529cd531e463c246a94127878e005a00dcacf166a2a8c5298b57024e0acc00d4fcf878e17627e2c00d002a3c82499ceab117e3e147e788f312663f144e14fd18b5618f2791cf2308653f3e45f853d1256310c33e869d1996276a7e6c63105213f2e1e984329f930d640d081189f8f1a342ec4fc58642332a7e1cfb91e273aec7894f6581023d927dfcfbf18853aae34c8eaa9f833a2c4ac4fbf872624aa705c3891f651bbe1788238829b382c29a40b98172053437782dc9f7b11ec2054fbb96ba1aec5ad4f9d9f3a236a491c9410722248a7dcc3251c252dae58e8b7b076e2daa7dac4bd02aa3ed47dbc7570a693ed62988155002d242e7af890b1329)) (q (ReplayFast.packedGroup 6 0x194c32a86f10bce15146214feb847e09d413d8a691b62299a7c2c3b914d9371e5e38d658486299a38fc1d50e3e29cc1248da68e3f07541718bc514ce0904157821f191217741a48d7f14ea18c438f8a771772004c6528a578772299238fc6610e3d1e5e17284650812102c26d84fb09de177453d8a790d76064432b8d290f321f222a5ca7f176a2ee426d84fb09de177453d8a7908de152c53782e50d76064432b87c90f32153c2bc857d14ca359409a8e588a9729fc5da84fb14f611bc2778a791772177427b84db08e602b40d08da514d60b7c7c2851f1b8e17d46568bdd14d2299c1a780c503aa3294532818b0afa152c1218a570f2d371e53f81a1015a11cc6d28a6b05be2ed427d8a7b08de2ee42ee84f717c229f404682f105d629a47ea8a6d03aa16c4126821f0e321d3c329863114ea371c77f80c3089a2dcc7ddca6714763eea7c2ca7f034202b42398da514d60b7c5da84fb14f611bc5dc85dd1f0a29f404682f105d629a47ea8a6d03aa16c4126843b043e29d438c86310e9e335a7c2ca7f034202b42398da514d60b7c5da84fb14f611bc5dc85dd0bea32b42f78a6914ce368c53a86310ca6090c7f587c69db3197432f8a7714da0bac64d47f1815204d43f88055009e002c0078ca509de29e426a84fb14f613dc6b18f851db229c4203847308aa110c4a34f8589de29e427d8a7b09ee11dc76cce590e1a3b6435d8a6f069e322c5ee8f689ef317a41df846d08013986232809904c2198467d804698eb2eec50e4b2789a62ffc0814aff811a1b1423a8674903b0c8c66544f989da138c34944f389e613e4607471f813e1c7a40cc81d102908ee57f823a902b205440c49239f0a248a57fce6105112b4627f869288872bfc568844314ed2bfe222843f14e92b2604c8c7514452b1e314866e953339fc4e94a9788c216042434a45801e102a516c55d0d891de621f8a230c621de43b4841894530d240914a23887e3de2510c02d00a128661e383f29427284c5938267145d284e12d825d1489283e0dc8594906f20dc50c8a13049a283a50cc25304ca2a5a41bcaa115322862406caff145228b2403c807036606ac41b4807901a06c44034a1f9442287c511824b15910326064815e943f2b1c1268a1ea0a33f4c33849598d3e2562763c4ad1d8d3eb61058e7c9e83016406c8178956b0a346b44a85950a2ad270dc4151e82148a563c25304ca2b1a56ec6951c352aee1c98ade951b1a2c34785fa8e533f841468fad0e512a261178286949306ac55d8a47951a05bc56e4a1182de2a22506ca11148e28341578a12948f0ac41598a329477299c2e08a70946328ec3188a469423284451882b51491413e35485b10bf53d26250867f1e92135a725c3e51c96357a826c01309763fce29a8ff30a5d0fde22d845707b2104c1fb420f87d6083a100c5af0402357a65bc563196d412e3028bd50c7541261ed8e10991b32340225047847a09fa822c59f1bc9410e06c8862a07f125481f5041822e004411e503f8382166a1a6c605207e0d343494b93851a2e4a81fc2f11c5940f61d28118a0770f4c294843aa0730d640d08fa91c2a046281bc39d108d40d625784d3206714d4739ce730a5d40c60f282a4998f0034663502f805e01ca816c2070ba940ae1f284d08213042400b4b2b8c362cac33741578852055a2b5c6ab0ad61b22814c47915511f0635485fc8e9b3e643e043dd8a261362050c3c108321d341ee4027804e02825b7c6250c1a2dba658c4a50b420f6c2e184151961409e6f9850d204b00dc268502387320c8c1b750218b6218f2060c0bd018214c280fc48f08a50b861a582e0950305c40b58a80a03b310441a501b936a20bc283899e85c30b841114f918d123e4280cc26d202f075c1a982f1046d3a662368e98881f11cc2074b499692098c12e825116452d2680b824304aa2d2280bcb3304922c9a55bc59301621652558cab114d12ad653c8ab502da2afa558cab102da2ada80aca7114d229cc23681d1077e1f9a54cc24b1531400600f9000a02707941515011833a0df468b500f88f238c2806cdf30b16068c26984b3023140261e583f0a00f07945f8500184ae00fa7fdc0810112126a41fc471107d3d1e4be8f4712fd3fe60af8b7580162dd27fbc32306e13fce0cf815e9fe3068c08e4fef8b9e3c6a7f5cc451c752dd600983f096232c445ba42ed83be0bb411b4fdb81563f061748318999f030c6674be380522f8a7dfc477079a10427ddc5e51c761c643dd86129f6b34c41fe800718413e8e72f8dd50bb13e7e1e387569cfb16a473e4f9788de19627cac5570a613e1e05d811a9dd3068408e45558aaa3ba42974f7d8a7616127bcc45f09053c6e01c8218842708cc1094f11819a0d1a77dc20b02b62ef42ea8347079600dc071801687ab1a34298853507aa1d5a76ec47908653ab62d885fc9d37104c2294e7d8c3a1752738c4310a5d31067548c411d41395e01c81269a47158c6914de38d2a378a0c9c19302bd323e04f8c8e9c6702b40d28c929c4f0bb40464e2388ce0f0c1fd41e7854e0a8c0f3863a9c17030c72b4de9871e37a2704c097008536c623681d10fcd31560a48c549acf0c8436946d783a21b5c73e42dd831a0b72664c6991db9320605d8e2698e300546d84c07869639f23f3c5e90fce369a5b9c02b180d2d8634a87c4967b) (ReplayFast.packedGroup 6 0xabc43d4417882e29a413a85f51b29105e23b8a7508e629dc23d845d14fe105c5368c911a3e09f482d905c882f0b8c0548bc514ce074453a8a7b14ee092404f86611c8629c42208ca5043a1c4438c8c450ed21dfc3af84170a7e2f32721c0a9026a390a66fc5e514fd32961a480a9194a04d466f506981362994124809f14ee01dc0478c370446087c53581d114ce0d2c5378e0f08e629fc6928a728f2f29fc330808b080a1e5a75bc6611d6d419e1a98a6ea0cb0d4c08f8e5d818a3ea2122c1d305b6091410f4c6d81663972169c121022d0a3e16982af18da0a3a831c5dd07fd418629a8576a0bf18bc155505d88aa11044424d65847e02b46718d64a0b700ac6b2503b847e2f140288a67001e3fac1218a689fd717d46ca840a9ef302ac0464f25876a29ba240c0b314ee02bc532808f010a0204538844118ce1b7c37387550efe105c240851f0af215fc2b78a7a80fb01f472ecf2514ed01f671c8a0700f201f422e810d02423974614c34919ba103c2048a710bba1ac41e8802106a229a41278c288fd70b5416d8a6d0fd629aa71cc10d026a3de453b8e3914de0d3c1aa8feb1cbb39745394feb87a22ed27bcc10d08c2117c5398f4f97aa29d2792c46514fd39762368a7e9c730ed45324da1879a2ed26c9c7211b411d66090812d0eb229e20c2c185030e298c09c84eb01860462511ca231f0933ae53c81390eb1288e04e83c308be347c2208e39144606240c38a6f14c604e453c8ceb14fe1dec61e8e2307fa136c2f48d9306a629a2511cd1f14e202ac13e809d0786117c72e83fd187a1dec3af8a2305a2318a72ec47d0826347c22a8441015609f42ee8bc500a22214533800d048639745344f198346046277fc13914f132ee5368257013e0b6482a86611bae0c041578a6a8a87150c2434c3b803e34b243ec00d002a078c0f08c3b03be07ac04280a9015a02ac53682cf03be29ac1578a7914ee29942c080150812102c27985f50b3229f412c887c987713e4204808500a12ede7c28a649597075c13682388bcf29fc2f380a9026a390c5388cbb14ee32b45db8a6700aa002c13e8275194a29b45348acb06923de461d8e8c997704d465d8e3914d9399e63f8e6394d2371c80a4cbb94fe11b42f380a9026a390c53883bf07f630f43bd81950cc2027c65d45e78152136c09a85e71c860efc53845e78152065409a811900162edc0268a770bce09f453647178132010a0a0c61114f22f2c53883bf028229fc1cb865d14da1c5c7338a668c23398c53883bf0c2200ac5338a7f0cba399e12e8e329cc700b4281860708c20fe453f83970bc629b473183ff09b6065409a8c4d023209c406384d30bfe406a731c65d0bc61d8c3dc8617047e3132308ca7f0bc6365c32e87630f72185c11f825104ba18445348a670b7a39560eb8e448eaf0e5c53f45e79fd6179c503454388da1f3c63d83ff1e4a29d42a1875714f538ce2f18a3b1b2e3c6430947278786311c3b58c3d1b2d0a4616f82910e4e194a705c479207537061e08a2114e134966568a7d0cbe09042f4846d0c2e1ed43ad8c2d1a4909061268241049629f45338a071a3232b453b4d2587fa001c6d34d19872e29f468c8a07178a02a452b4d19813e0b8c1258e98907f113441f47338136062c647454b8a5a2f92152c0750bca093461b87190e9e335c317863114ea152c5f241a58cbe179412682d5039e001c00081d514d60bbc15282ab055a0df41808a630e6630f43718d97008629cc50381a514f611bc0c7877c834b0bbc23d81a51c66369453b80a908ca3d3c0c38a6499af335c232846f14ee29ec68c81d514d60bbc6938a569a33197c2f2824d05aa087c38c87bb0c2d323e2f2824d0efb0b546108a2503aa299c72a8a6a8a9709340c2807b0efa11f42a58dab14ca061c0c58dc08a970f3423b865f0bca093416a8da514d630dc38c8c2d0e9e1b7c329862f1dfe11345388d250a96281a3bec65f0bca01ec0c282d514ee0e5c5398477079a1df47058a6f1a3236945358c370e321dfc3a78c8f0ca610f431784349c1706440c68dc194f614b4531477d879a11dc32f8bbf087610f4317848319ae1e6c3be4d1994ee0bd430386730cbe0b5410d8d1914c6061c53280a9050e22b268cc5e500f614b453d818b14ca030c0be8dc114d630dc38c877f0e9e121c2a286569a2b117c3764ce9876629ba3e3c185030e1dde531852d1c16030c1c281668eaf118467487c70ece30f43bb83fd191e0ef400383bf087a1d5c5384ce985b2198404f84610ca6195c31786b919d20ff461e877b090e15e47338a63031a29bc17883531cc533a60c283bd17a614b4531818d14de0bc41a983ae8eaf11e41cb8a7d05b21984230900f0eae14b43178a631a3206340c38a6714de299468a8a690bd209043298ce9043d34560c2839714fa198404f82f106a602340548a0704c2179c68a82ed14d53c9616c8661013e118463b83c3077e279c792439784c619842f18461072e0ffc82cd0530ec50e5e33082d9013e178c23089e720b21dec3e3875f090e195c2a1869f072e310a82cc6610bc61edc30b505594da198411f809f0bce29f482a90578ec61b946cb8003008541562f190538f72185a2f3c2d9013e08fc74c8a690cc211844f3826f14ce007c02186df0dca1b9c3b387350efe0c0424382ad055e0ecc5358bef0c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x29ac16f809908ee29d432186310a9315ec23289690e1a346c742897b12c2121c2a486d88a8b005420642458bca0b8c129821f0e321dfc3a78544844b073c00a8011001a2b442ee85b5048a0d2419681f10d6208cc27b85fd14d2046464882e3044a04845038c2d0dbe2ed453b809918ce31a45388a670ba2331c5ea8456848b16d42ee8011001a2b446e2811f1c4229dc26d840709f61abc0598c9b14f607940ed8c0f0bfa0bac2378a6b14ce29a43368c9114de127450381910d7615e4122854f0f3a1c626e2c5b50bba0054008800d15a2026408f81171c42101c357812103ca076c6078fd514d6299c5348c91140e091461686df18d12106196884103e135961da80af14c9309623282e50ebd1d660ea8099049e0d2c6128c8914c631146e28a7b01861d6402342bf85ce0afa69ac24b1c11349e53481d114e6369c38c87011b7a349c53d84df1dfd349e1168a771dfe2a5e04c8a6914e607446d387190efe01545329015152e198432e8a6d1a3e29f263ac27d195a19b463a4041812a04ac0204cf380aa281c534824f07f217fc53485dd00aa281c236812d17820b8471d8c3714de299c53582eb057d2f0638c8c2d0e021b7c1fe800300891cc609b87308ca309f413885fe8c23026423682df0c2206440c58a6f14ca0bac24186510bba2f0411f8e9914d209cc1358a7d0896299a328c0af05d602642368cf3178208fc74c8a6904e60d4c53e865104792f06057809915a233dc18c81370cb629e426f857b17820ffa679c5e30bd229f45348a2984e60d4c6954611813211b416f87a50dbe33cc51485e914d23754533801f0c22010a514c2df08da33cc04c86f518461bdc38087a50dbe2b4436a87cf07fe000c26d80410c2204845348a29023933ce04c86f70e021e9436f8ad10bba1b543e783ff047e000c26d80410242046408e801100160cbc063825b1b36299c1648214987f026402a8d1f14ca29c40c58c3e99af0b7c7e64ca595a201545328a2314ea11e463f8a69193f17a453f422d88ea2f2c64f8ca514da29f40568a7314fe197c1168bbb19c6299c12c81cc845b29f45398a7f0bc629b40568ad1011a335c713826d045a29ac1678a67055e22f266bca7314fe29b45348d250501329602a8a6519da3c9264fc0ad08ea2f2c5398ad1195a299c0548a6d1a3e29c463f83bf14d229fc6b28db097972f2c1e7801300aa29945688cd309f6047c6ce83b5069e29ba5e5c47b1999091e56882d105b23de4536409d848e09345338bc714d9026604c809d1795323612786d098f72f1c5334c618152281a15fc2bf18c13136155843b06d233ca5e6c09b012e2f2e5328055140d2b460ca8a6503423c924b5c5f5047125261318a6c90f71e643b04315857e0c523f8cebb08110ede1db8a6c8f6f337453842a5811a369417882eb14d629a453681d519be025c1528e408a8b0b8c129845d08f611cc23b865714f629dc53a80991a2a151424346518022068417881e303c2075c1a98cfd14ce194408b845d003e097c26d81210f6a29cc7108ad08f6b178c64683fe8de7014450346518342047a176c77114de1bcc535807705a2181c0598c7f193611c45398a7f14ea178c3288a0706a60bb460a823f1876299a328c1df0ca11dc61728a7e8de70b7c53f4651815609c4174823900a229f4015802d0bae00b40158a3b14ce09c412e888a8c33015430bca650c270d4c79246119baa096c5334483815e327a225c461003e1c5c373877f0dca1ee436f87670eb6026453f865d0bc6365c24384830c260e6c63d83bf14ea112c23c877114f61ef42a086510cae0b7c69a45e786a633a229fc65d0cc229f41398a6c882f09d47f541cd94e20efc719413584e209d4536839714f902a652b805580aa105c0e68a7d015239b453c813514e6184453b8bbb028228ec45385d7115206962f18a7e828300ac6264135826a02a611f81cd14fa02a412e8ce314cd04d602a80a9032a04d40d28a71028229b413882e918fe326c23b84550886225a0a0c055028233a220bc14114de09c43f840559c8601520d2c02d0de501560e68a7d14d229fc2f282e300aa08fc20b8fbb04ee29b430b87b5185a1d9c170821f20d229bc0d2862f19ad105e0e68a7d14d2179402a823f0cbe29b413b8a67147638ec38c87bb0c2907362f380a9039a29a413a8feb001e01420e6c41714de21ec02ac0a9026a01520a0c0a90c32014430c82f1032e02a411f827104ea29b453e853f011a29cc53f81410bc6197c53b8d27039a11c453d8a7914ea137c82c8e228c3300ac0168a710c3208fc138827514da29f429f8a73077e29fc32f8e328c33003417882390c3229f42fa85e68c330bc40068239005a00ac5338607147609742eb888a8a7f02a40cb82f1011a11cc53b8a7f0cba11dc53a847b14f61174303853f14da19cc131809f0c3229e45e584550882252230cc57b090e1dec3db86190c2e16f42ee8acb14760f1401683f3081a37cc4b5453f8152065c178808d08e6181c138866f1fb5105e20b853e978b102c1e28a7090f709f43f8c3b314d914fe29f85e78bce29ca29fc0a91c1e29ac5e28a670a7e09f453682db03a208fc652821d0e2230bc6cc862f14fe18c453a8d7f079a2f9430e87f1179600b46b983f28fe32f546bf85dd14fe086c3f8453f8152383c5358bc514ce322c1218a6d059e) (ReplayFast.packedGroup 6 0x298c17284db09f629ec0c7852100fe1e642a841c594fe11a45688097011a023c0a78a6f0186298c17280b7048229cc0e2811309f60ec453d8369031e30ac6e441c5848229cc53f8469082606a45688097011a023c0a78a6f026a29a40618a63018e0b9405b8013082217740e2906114f5090653f813514d217a40d48ad1012e0234047813514d2030c53182e508ce3ed40c38a6500aa1b4450341c5831e234c03f83490dfe0ec41b48dc88353025c09a8a69018e031400981c514fa06a45ee8a7283532b4404b813514d229fc1208a6d1ef20b7204bc13514d206a404b8a73066629fa04bc1a9047e04d45348097049a29ac22e80850186298c172847b08ee29ec53a8a7f031e148437b876f18b6370416ec24f140d06a609a8a69012e0934535845d029e29bc0618a6315a206a4539847b08ee29ec53a8a7f031e18c464141a9826a29a404b824d14d629fc0ea845d0186298c1728da70bd21c647238701031e0b7453d83c3013711e453a4097826a29a40618a63018e2b4404c8a7714fe11cc23a847114e629ec29b8a750bd21484199809b140e025c04a8a6d14ca1cc453c8cf312bd026e531809914ee11c453a847514f614842398a7f00aa29940c1809b14da06a463a85fe83530154532809b14da29a404c8a7708e629cc2f4886b113e06a413b88271a4e299a199c24114da093c6e38a06849b117409a8a690186298c172824d031e061c53d8a6508f6015453f8a73140e17a4646424d88ba02140a78a6f026a29a417286f50ebe308c3cd8c3d14fe093423b8a730bd20b740038da7047e090453683330c5e318c329433380220ddc15542dd88ba0ff2126c0c314c60b9422e813514d201fc37f8a7f0ebe30f405b801114ea093415583691b920b72126ca7514fe117417286f70ede1d7c61e862f1aa6093429082dd94f611ec53985e918f1093622e80130016107420d83c1087a0fc453841c595a209341298a6d1ef2281a0d7c5310875053e0618a63031a04d453482e5016e00445688a7f05ba023c04c808d14ee11cc23a847114e629ec53a85e90d76148419984df14f2053c3e4876d1f2e311c3178e3d14d5053e04c8a7708ea29ec2388a750a4201e437f8799029e15340b48579035e071453243339b9621ec3ec42dd94fe030c531818d026a29a4172833306fe1bd403f875f18461e6461e82dd09b6194453985e90802001c642465189b6030c531818d002613ec2778a7b14f21aec6948bb914ed0b760618a6305ca063409a8a6906fe1bd43cd8c230026194453d82dd0bd2103453942dd8d7604d453482e500223e5c3178e3d14d638941a482dc8ca304d453480c314c60b940c6837f0dea308c0098cff14e617a41a580911d1a09041278a6714da2f1c503437f88de11b42348a7b14e629d427d8fbe866729fc06180130bba0ccc35786a90d620b741bf846508da29dc5da8a7286ff18bc2ee8a7f14c6063417286f500fe1e6c37f86590d7629ec814818d016e2b442bb851f0726054216ec0c314c604d453480c505ca004471e8a6b06960b72199c5dd14fe030c531818d071e04d453480c7018a0b9405b80130016004434985b10b5238f4535837f03aa0dac1998c5705260ab43188a750c9e01fc72386ff047e054410a851f14ce2f4c0f78a7b0d9a1aec49c464f802611bc232846d14f617e653b8a7309f62ed2199c2e5016e1c8c61786ff0dc2054423684690a3e29cc5f28a7485bb06341c7828b06d638941bf89030e2a31143a5875f0c9e0b7209acad10666041c1a98a6f026a08bc1d983b514da0fe667b8a64826b0ccc1a98a6f06ae030c53180c715a204d40478099011a29dc238847514ea14dc53f83f914f504d60618a6306660d4c53785f914e6004411c8a7f031a0b94568846d00fe1bfc3cc813514ee19440468dab01662eda328ca7708da063405b89e708e211d453a8a7b0a421aec0a787d90a9a137c752413588da08fc09a8a0720aa09cc36a85e314f917e60618a6306660d4c53780c5018e0d5c3498113002617dc7df841114fe29d423d8a7b0a6e0fe636685210d76271a199c0c7018a004411e833314e617dc2fc86928667004411e8a7f0bba08dc0618a6305ca0fe43b88651140e1c9c3f8818f14f611e423a8a7514ee0ccc82a472788da02dc0088099012e29dc536847108ea09cc53a8a7b14fa0f0c29083fd0e4e1d7453586fd0ed2372420e836920bd1fc63288a0714fe11b411f85dd0da919461fc80550ca22eda3b8c01114fe08dc568808d0ee2281c09a80ad14ed1dc6568808d011e004411e8a7f08da08dc11f85dd0186298c17286d515a202340c7818714f629946d58dbb20a90b961728a7e866729cc11e8237182a177411f865114ce30ec50342e585b229b41728a6f066625844b482d100222b443b8823d046e09cc82783ae8ee30b94537835312d10cce53f82e514de0b44568877114ea11dc046896112d2004c005801105be0b645358a6d0c721fc411e82370bf20c24151833320c91fc63b88a7508ee258416f8a6b0c72004c19787f08ee325a44bd877120cd31a61be8a6292f7104c4b0896905a20044554823c92c325a453f82df14d638ac172896092d31b64534496186ee29ba36cc2e314fd151636284f98d0e18ea279c4db0af629e42778e2314e507862a284f314f607840f184f914f2077c00a840b14fe)) (q (ReplayFast.packedGroup 6 0x29dc1168a7a85c313bc08c42a580aa2994172833300aa2994152818b14f613ec5398a230f8e29d2152c33315a202a45368d1f01560b841528a7f14f611e427d8e6718f50b8602a8a6514ea288c1708a72854b14e40548a6d00aa09f4152847d066629fc1a584ef19220f342cc8feb1112416c534434b88c602a45368d1f14e20a9404c833309b629cc1df83fb0ec230f43cc877b0a9e121c324864b187d0cce02a800715a2046409c8a7906660d2c5398a77054a0dfc53d859909be255a1bfc00715a2047c08c834b14ee01541998a7314ca288c53a837f015229b468f8a710156026471c8ca508f2097c7bc82d11a610dfe5328ad10316061c3bb8a7a86970ccc0038ad1023e01545328f8514fe32b45338d1f0c32398a199c05514ca2f5417082e594ee0ee463a8a6c85c329d423e80a914da09f468f80ab08aa110481d8884854b015453280070afe16046758a7a84bf118465c425994da198c5e6847714fe29d412f81d703be299c53582591b51097e23b8a7508f629ec53f8bcd000e08f411c823f051e097c630428f8322419a12fc2d908ba3adc378844100320f1400b4253835229ec23180991baa299c00f824d08ee29fc53a825314fa097c32e804315921b9c538877f078a121c2bd8a7909de1032129c27303c225aa0d4c47b049a11ec53681a909f610420d4c099077a0f141e68a7114ea117c0d4823f1bae29ac53f86610ef106a61e28a7100420f3453a81a9159109365688c7f007b02bc53281291baa299c00f80af14ca02cc53b803d011e001c1208d2b047e00fc53f86e70a7e1dfc3ee8b0114f509060578616839f073c1478a6a8083007c04780410086299412b80af14d901ee12582d5179a001c56886e3188a011c03d81210692045a112cbcd038b121c0d4c66114fd01e62d585d880ef0254532803d179a29b404c8a7700f201dc5688135193632540918a7f14e629ec3b185e318461ee40c682670f6a185400c8001003e16f410f8a6714d2075c1358e44831b001c56884db09be046409b8a78826b281c5e68a6d00f2001c56882e905ce29fc5348a6b0bca094c61b87190e0204d45398dbd1782136c0908118826b281c5e68a6d05d229a41298a7f0bca0b9c5358c37185a1b7c38c87bb0e2a1e643a5873b05d629bc04c8a77029e04841a5811d06ce185402283370b7a07dc00c802114ce085c09a8a70829f001c5688119022e136c27d834914f61aec63987d90e260da428f80b6823b281c04a8a650c0e04741428a6906962f34536809914ee01e411f8ad114fe179417087150e3230b439d87010f761b7c09183030e6229e4096804506ce18545e0801900420cdc2de8a7314e2086409ac2250ae1048e568808f013229dc5e68a6d14fe326c0468a7308e2365c1e18a74823b2f34536809914ee023c11f8ad105d209ac1388c7f1936299c503847114fe29cc00f809514ea29941e18d970e021b9c022812d0269030e38e8ad105e204745358631018629cc2fa8e3514ce366453682730472078464d8a76823b11a408e8353172d04763ad85dd0bea31e453940c38e3a18c40618d9914ce09bc80b40c388d20f0c3ad8a6d145217741fe40b782ce298a048c58b0add01fe2398a7680f7092c69a8001043901d623d847714f6148453a400794fe01fc0038a6d05d60b9c1748a6f14d629a403a871100f617741a58e2480f701d4388807f000e29b41748a6905d629bc1738a6b00f629cc1a5812280f701fc0458be680eb030c531807f000e29b41758a6f05ce29ac1b582e914d2075403a808b05ca02dc0098c2f0dfa0a4c0a8862f0c62147c21d8a74800f01fc0038a6905e233a2003c07f0106002c003823f04961bca003cbcd00ea01fc04582e5002601ec53d846f000e281c08e8a7319ca2f347238a6b05de0244537411d979a17a45128a671a32349453b400780ea0b943af8c3d0dea308c568814f14e617a46d388d3000e00041a484011832136c090811c829f01d4172807f0116031637686f10bba025e0108bc480f7004c03d846508da17e203dcbcd00ea01fc06380c505ca004c37a8c2300f629bc03a807f0116004c6668a730bd2024203dcbcd0116020c1778c8f14d629f40ea871f1b4e281c04b8a7280eb01fc04580830186298c06380c505ca004c03a807b031e061c0c68a7b14ca29bc02a8c8b05e229fc5038a6d14d2092c04b8e9914e504d63988a78812f2b4415284fb14fa2f6c208407f8186298c0098097048229cc03f818f199a29ea03fcad1012e023403f8a651b5629fc2418a6d08ca06a4047814f14de04d453483330ef901fe53f864f0186298c0c38333038a29d453f81a915a2025c046808f026a29a417280b70026004403f86f50dfe1e6c1268e470cb229ac3178c4c86670904539809700263392126c0c314c6061c04b824114e6004c35c8ce5026a29a40618a6305ca2b4404b808d011e1bd43cd807f0dfe090453981c514ea29fc0d4814f14de031c06280b70026234c723834914d60ec41b481510a3e10ec31786390ca61a4c76c84ff14fa17cc208424194fe06a45688097011a023c09a8a690186298c17285e908da09020e2ca7f03522b4404b808d011e04d453480c314c60b9423481c514e617a4120c24114ca061c7da4241811e015474c8a06838b025c0098409038a1ae453f846915a2025c046808f0186) (ReplayFast.packedGroup 6 0x281c568866d08e629fc643849d14d60b7c63f8a6903aa026411f8279043e299c616801f0dbe39ac532859114f204b4022409995a2010c53e807f08e631fc5348c8714d607543368a7f00ee0c6418982eb055a29bc04c87110e2a30bc3cc8cd718ae29d45318bd509b635fc53f85ef2042368c2a5851f0fb229ea04cc055029e281a03fc04314fa0264336807f14d209cc7e0407f94e6010c53e807f013219b40c68a75034a29c41df8a7f0136059a0d2c44d093506365398043013229fc2368a7d0cda01dc1e183fd0eba059c617823f06320c4c17382ad14d6075466b416788da1f9c6d881d514ce0afc535414f849e30da04cca7314ee118402a8a07013201fc03b8ad118fe29a40b3814f14d5059e5688c86829f0b6c6464135988a389208ec2e70629026e02a82dc80ff010c03b8a7300fe2b3c156804300ee01fc22e808b14fa01545038c6b063229fc53b865b05820b245358a6703a618441488a7b0c62026a03fc08b14fa01545038ad1047e09e41398a6714d2007c53f8e3b0e3230b438086df1cd6299438b8a77192a11c453d8a75031a372a03bc07714d201fc64f8a7280ff010c53e85dd00fe29dc6dc85711afe116203fc055140e010c53e807f04f2299c00f823f00ee29a42ee811d08ba11ec23b8a7b14ea29fc171812314e20f14206856101320154503800715a21c5c37886df031e06443ad8a6314de13fc27b84f309de059c1bd84d31a3a1a4c21e85cb07d9048e23e844315920f0438b86450dbe1d5420c411d80aa281c0218a7d00fe09e4533801f00ee29a411f8ad10e2e1b7c6168c0714de0bac04640a182420b8203fc07714d217740218a7d14fe17a45398d7f00fe29dc6dc857108b101fe03f82e705820c4204bc57b19f61c5a03fc099008629f453f807714d217a453985dd1afe29d41718055140e29ac318807f14e20f142068fbd14f618fc2a4809589de29e203fc63108fa11a40108443078202843bc85bd0c4d01de0218a7d04e60ba403b8c6b14ed01de2ee804314fa09cc6eb8a6b15a229fc174808d00fe29cc02a8a071cbe184453d84790c8229d43188055140e3754533827304b6223a021c055140e010c2ee807714d2093403f81a514e501fe1748055140e094c03f407799be010e02a8a0704ce29fc3038055140e2b44021807714d217fc0918c87011a29ac09a82eb186e29bc38a8c2d0e961e6436f80470242053a03bc04314fe181c02a8a07000e2b4463f845d00ee29cc546809714ee11c423a82ed14ea29ec1e18d970e021b9c04a8c1514ce007c1698044812b015450383c31b2e1c0437382e915a21ac4117828f039a1b54022809502420fe204bc055140e001c04c809714ce30540eb86b11b2629c412f80210e021b9c38b407788ba0ba40038ad1193611ec201840714ee29ec03b8019002e08cc6e2407780aa281c1748ad1193629dc32e80990e2e1b9c3bf87dd090e29942bc857b14f204dc28d404380aa281c568804314d209341748dd514ce01dc04b8a731936094c53b407780aa281c0038ad100ee04848208119025a0d4c3598a7914de139408e8c0f0471025e02a8a07003e34b453a8471089629da021ca7f00aa281c56882e30246321c0468a6b026a30dc61686df008629cc23686d08087015450380970085048e1718055140e2b44045845d02461b445398c9b08f611dc53b8a7b14ea197468a8245031e06440ea8a6314de29ac1be8db703a2299a091c055140e001c568812300ee1d8c0908c2319b6045a0e6c055140e001c010801f030b29c45338c150157075c1a88d9280ab015453f40a9a0ca29ba02ac185054a29f402a85dd0bca178c5348a730152299c5658083013902a61528a7d00aa178c53985e514d217740c280a9010621f411c40a9854a29f40c280550bba178c53985e514d202760288d951489015602a8a77030a2eec05682a514fa338c5338a3b04ba222c2eb888c80ab015453982a514fa0e5c53680ab0cba06145e38a2114ce09740e64055830a0a9453e80a9010a11cc23b8a7714ea08b45368055178e288422a84410bae28ec4a2405581520a9453e822d14da01540c2809d1b2a29a202ac05514ca11ec53d847314ee15fc0c282470b2e228a123c47714ea11cc53b8085030a0a9453e8bc7144228ec22a84410bae2252116c0a908ee29d402a8a6508f629ec0c5847314ee15fc1528a7d0cba026422e8085030a0b642428a21088102a61528a7d0152252405482a514fa2b440558c7f013a29a2054cad1045a29a40548a6d015631fa116c05514ca2f2c53d822d14de0edc5e58a7b045a29bc35d805514ca062c237824715a202ac6438a6b186e391c38a871901321e643a78a770cae3e5c32d8631093a29d42bc8d131b4108b623782a514fa01545328ad10e6629b41758f78830b01545328ad1015229b40c2809914ee08b413b8c9a845b02a45368ad100aa29941168f7904ef0bac792422d94e608fc0548a6d04ee299c1388a6915a20a9453e8185013229dc53f85e51c761c64380800708e229d46e584db1a4e04620c2c0a914da09c453486d914fe0a9453e8ad1015229b41168f7908ba09c4534827714ce08fc02a8a650bca38ec622875f031629ec23a818508f629dc54b8a78845b02a4536827114d208fc1528a7d00aa299416882eb05ce29fc5378a6b0bca0624723846508de))) (q (q (ReplayFast.packedGroup 6 0x197c04b8020807f000c086812114da0004047808300aa281c01f86df2002299c0eb8237008708fc023403f8eb6000c0868a6d09b600fc53d804305b229fa021c05514da1c74000808315a2010c53780450bba08ec6e78b97047a073c533404588d61d6c1ff404388d6000404781910f4900fe00184db0002020c02a800709ea13f45808c0f1b5608f423090628007001c568811f007e29b400185e714d1000e0018a73193e00fc53682d500aa281c125800314e6001c568811f023201f4000808f0da100fe0018a73000e2b4408f811900fa04841a48001011e0154503803f14de0d4c534824f008e1b7c6168c9f044100fe6b280008007001c568811f023201f40908001010a015450380030136337401f80b509023d3a01fc00715a20464090811f0002023c0428055140e02cc6148a6d176a103c3f582d70b661ac40548a688007001c56881190002015400180219b56050a001ca7f14f2008453682d90005008602a800715a204640008005815e050a001c055140e11f40038ad1023e046403e81210002023c04282f50cc202d40e082611cc2011c2bd86df14f61d9c2ba86b90d5a0ecc32b8a6f0bba0d3c79a400180aa281c0038ad100860264539803f14ee0014000847b14f629fc0c58a650006008404d8a790af63982001c09914e60154503800715a20484096809502310006010803f14ee030c04c8a730086000c53482d500aa281c125800715a2047c1a480450dbe30b410e8223000217747df8cbf14ea29c40918a7e808b008401f8a77013229cc02a8a070086000c534824b008a1eda010c03f14ee030c04c8a73000629a40218055140e13bc27d8a7914f615ec03d877b044900160618043000629a416a8055140e092c5e6800514e200843784005818602645398043000629a416a8bcd078a1d7c0508a6b007e29dc04c8a7300862b44002840b1b4a0234204879714dd0016622809914e6001420685dd029d001602a8a0700862f34061800314d20b5404c8a730dc21bf4125808b014229ac568807714de02dc35c83af1a960d241b4837d043a298c002807502a102de26d8043000629a416a8bcd00aa281c061809914e61bdc3a7879d049600fc53b8a7f0cc21cbc156847b14f6022c0508a6b1a52195453c862f09c613b481840a1807e29dc061809914e6010c0018a6905aa0154503824b179a2b440ea8e471ba21d7c2ee87250f361b8c0228a71078a35fc2058a7514fe022c3188661052619541c98c8314dd01160108716807f0264539847300aa281c021800314d2092c5e68ad1018a04746d28a6b016e17742b88a71004201143b586e3188a00fc0508c88808b02645398473016e177420583bd081e011453a8a7f15a2031408e8da514d6001c62d851f09f629ec0c5818f14ca298c0be8160816f011453a8a7f013229cc2398ad1018a04746d28a6b0c62000c53481d50186010c16a8055140e092c0038c370e221c6461787690e9e0a4c32983690cb6126c21e841b0a3e052c05b40c58086000c53482d5179a015450380c3013229cc239824b0189053e0618043000629a416a8055140e092c5e6800715a23084469800106920b4c60c411d94de11cc5688191031229ec5328cd309f6163c6ff8574808b000c568809914e630cc02182f5008a0bcc1e68473000e2f545f084f703ca005c00c804514de02645398bd50186010c5e6800314d20b5427d8a7b032213bc53c8055140e092c60c8055025a281a022c09914e611cc02a8a070086000c534824b15a236945358d7f0bba011461b8a71185a008436f8d3481870264539800715a204740618118823b0264539800715a201f408f80c389f629ec2378a7e81430d240038ad105a5026e09b81188133010c001807f94d20b5402a8a0704962f3474c8a7e8007000c1788a6f00ef0ecc0214045a04220fa001c04300aa281c568800314ee30cc53a807714e609840224077800629dc5688c98808b000c53b8ad1008a324c53d404588ce010c5e68055140e011453e8a7f05b201dc36a86f10bba007c6e78a6680ef0154503800715a20a3c0c88a6f0186045c36f87ee808b010c5e68055140e29fc2f1865f20a6415a001c04305ea2b440018a7d011a011412c875714e5011602a8a0714fa010c331826508fa0bd40038ad1008a29cc2038673112208bc08f40458eae010a001c04305ea0154503804514e601dc2ee8a7f20aa0b64330807f04c22f3402a8a070e2e00640018021003e1f3c5388a670ec617440eb8735042a0ab4180407f8cc211845e686df0dce1d6c3bf854280ef0114539804305ea373c5338055140e095c00f87170dca1cd465d8a7e808b010c5e68055140e001c56885f51c6a06a45338a7b003e095c2318a7f03c20b64330823d012e0a3c53c80a11831010e02a8a0714da010c53e807f008a29dc03b8a6905d217d4129407780aa281c127804514ee29b403b8055140e2b4404c8a67023a29ac61b8711185a30bc36f809b011a0bac53f8a6f08ca1d6204dc1d5013629b403f808b08ee29d453f8c5f19ad047604d804514ee29b403f804314fa01545038ad1190e047473c84770cb629c453a8021159102660228a7714da01dc04c409b808a29dc5368077008629f411f827904e6299c534809981321b7c6168e3b14fd026602a8a07003e1c5a022ca6d00fe01dc0218a7d00aa) (ReplayFast.packedGroup 6 0x191470d4551811210ca2a7c2071cfa16ac76b40b58096070405a454d892a19d214dc5b9053618f220bcb970c790dee1da838f0766291c55e42759752307c1ac409d84ea105c2fa8015013a020c11c40c9833a0dec064454b8106022c6c845498b6e16e41df454380be0c1211bc051010608da070c0e1030514fe1a982588a6f234446c88db18822352296c9df13ca18244ec449d81661272291c96d0a12207a15ac2bb05691486247867708ae029427e451f87b61eb409144ff8d161a3c2fe44fd88ae396c229424d894e052412644fb853616e480144f38a723c5422344ef809609fa276c21d0c091396815868d1abd138e3518dfa89b716e40f444838716218a238c48308e23e320ddc30b0375121e0d6850b0e0912160a4845e81f31a5407c4483870e23aa020c4a5029201046ab857d0311102e35583c50ad2102a240c47f0cd511de30f83aa88e73e6400b85b91c2911963ca87930e8e20142324471821a0e1c72642eb875a0bac33a446f829212943a28ff688db07ec102801688d72adc0e1859488d314341e68df288cf0e4c3f68c430e7e19f47ef44658d823f7a22fc3911fed11760648bf502bd115679686c2889706c46fb44439396273456089d08883176403c83d485db0bb460243fb8aa60fea20ecd211bb1106e529827e883309cc71582ce88232dd47f9440f939e06c443b4405901206ce0d9885c88032e5c7e843ff840e05ca1fec4eb07f734846c243f9815a09fa1e6cfcf0aa62fea1e1c1451ab50f061828964877f03940788016877b041c3a643b78d3e3cda1d8c42520990ebe3468fd887573bd46ff41cd86a607321cdc13117c50e5e2d887c0872b07747f7437f8d5615a21bec4ad204d066e0cd8c1a86d30c94789434f97d622021a5c6970fbd0cce1978fa883e30cb40f843198a5a2f4a18ac0f31bd50c062c183ab0a450bc61c78d3285db361c1cf42e78b3e169c36742db8a820b6a172c5650d890b8e11981e885c31a5c6ab42df8d2e377216ec59d0b850b6e1cc8c4285b3144c5ff42d782923be216ac3b30fad02de34b80b685a7360441f830485a306f42cb42c9895e05dc66242bf956e126c2c940fd868a03f215dce8313ba19344f042b593be31f44f242ad8ace14cc6a2852e855702342b285330a5e345c344868d1da21b3418d8642854b01645d282bc85271ab481e835885231a5434b894e851f16c42da82aa84ef10a481984bd01f600dc0178e0c84cb0a840f4425f86420cfa12cc2f10479094e0a481ab0722302c3818ff6849b10543c88632848f05247fb4245864a3f0a120c59d0c7908ee03b868d1ac108b62828f04844b0e4c37c418583060e147c0417d830a05f2111c59f0d461a12110c4292065087e3548a2c818711e4061419f82be05940cf852e843b0f4420441e1801a004407d41d585e233ba0e9c0831ab107460198ce0839f191c7a241cd83420bc41d341c588e210ca0cbc1970392020c1d341a9851a339a0d2c0f309a6064634884b109663d0c1a3418f8c6a1d0c1b7418d864a3f947ac418b9ce61d220c4cd4f181501b6017806c830f12f425d8bb2830b0944509417d9426093c1218a3882cf005473282a882c31aa43144151885218fa0a7c13f0fc9052e008800b042904ae015805282470f6c2e1411f87ce135a08ec32501de0d1a08bc3250b523f0c78540c587023e9a061c3c7087502de0698d5681632364467847f118502be29d878e803300645508a95055e2a72054c4d70a31028679885a30f65026e2d885ab0c4502664f48ec4812f354c804863a812b28b481f808c80ff188477d407d80b20aea03dc51b09a501de214864080eb06ac17e8b09161e18c45814055802e2e747ab404788a6011622c8043814e01aa020c6971ee500fe347868706b100f632285a30e5100861038e7c803f20541ca8818803300645aa82b31665006615a82b11659001e4b887d512f9000e0eb8d928003000402a8a07003202bc5328129003e29a436c801f14d200846168007069200fc11f8c8914d6000400c803d00061acc02080af14ca023c3d28e91030e31a201fc01f14d20154503824f007d01060008c6d003100fe003803d000604341c08812807b007c5348021185a001c1a48c8914d6000400c808f00aa281c6db8a670db2340200fc0070002090400c40078032000c0008055140e001c534803d0d5e007a003cad1000e045c0008019015e000c02a803f00421d6c00184db1b7a29fa00fcad1000e045c010875b0002006400184db01060154503803d182a1774533801f008238b427b8a7318da0ffa020c00100aa281c00c803d0bba02cc53b80af0006136c11f839b007f050c2778a728043000400c8003011e0154503800715a21b7c0108a69007a1abc01f8a7909ca303c0208c5305a6010a020c001003202bc53280210c2629a201fc003000201545038019004229a401e86af0dbe02bc532808f000e04ac0208c670309008636f8055140e093c0008019015e29940478055140e04a402340198006008453984fb14f613bc53c8055140e29b400c8a690002023c03d877b007e29dc231857b038900fe53680010162295a010ca6d00fe0066536801915a2001c2f38116803329b40018001011e020c02a8a07000e043401f8a7309de13dc27f84fb14f2303c7168a7b047a08fc20285f514fe005c53e846f0032)) (q (ReplayFast.packedGroup 6 0x116c24f838b00ae25e445f828d0571196611d86579a1a242211dc7ed0e7e0c8c22f8b99028a0a2c6ec85310476256c25086a712f1195632a87e10fda1cfc32b83631211195e191845f173205141458f95047612844bc85a10f95195634d8e1c8aab155c2aa46158c2a2552329c3b91af9155670e82bf0d12155230ac9710c2a25f402082910fc21e0c4a5864312da1f3411684131a46256a30ac97d12e2010432185e512ea1aa470e4603864a08722c0c0cd1ac50d8e3568e1c80e3167c19186a51986117a020c95500e20a44495804106c6180c4b28d9f0d5612942c088628c07259414884a512da218c0a48ea5121a1fb423e83d917f23a6c29345a788262aa2292ced505ad0d8e4b280710712010414885251b3e0d8c72c4525894a0e24475896d121a1fb43f98f8d07b22fe43d186ad1ea60c02168c10d12110106495804100e20a4429285a7071a259424782d10a06166c68581bd1ee90b46252848f15660f642298413175e14e442582d10e1a14622d3c1610712178428185a712c91786247884b0b36107c051818109fa003c5e945a78712218c0a485a682c3123c732870d0cde19d42f0855f0aba1024422862902c203ae2d880ea8bc3165c36586c50d5a36ca2d3c4a50fda2acc5fc83d90a4e104c80f452580e20104247892b070e0e2c2d3852512c9169e2478503109606642ae81bf0ce9149625288eb10c6052406c8def0f021e1c5fc870b0a4a302c27fc5391a8d0106020895489070a2c120404192ca24ac0208291094a25c4241860712f208dc00387e30fe61adc39587850e8e25f42f08909045e169c45f82fd1fc207ac2e081f3098e23ac27f8f108b4f1adc39c87f30f0a12941c388eb0b4e170430184c68b4f180c12f448385220104495897112f21adc3a385e112121ab425285a711d63cec45f85810905180e1c586268b4f1ab425285a68bc30c8c1c8845f1996052424188be8b031b1429c82d680832594148892b0082181c11b8007209e0e5c2d88aa91b4608bc14586b70e8e0dbe5cc89088083129414889711256160435686b70e8e01044ba85b1155218f4209828b175e14e4366838f0bc20dba020c92b0b021f8c3d584a51b1e17846fd86a312b61c344b686030082218c1c488eb03e61852301c60311d607cc3138615871622fa301c6ad0b4d178635684a5064223ac2d3c6c5071214e416b88628b0312942c086b70e8e169c5cc828b204225d22d3c9071552104c76a8bae8b0312942cf8909064632aa223c26d0f5d0db617781e709e6401a0eac63f0c2a18f2038c94b12ca24ac0388971088e25541b68e170a7225e40ea8cb086db0a44252858112f225d42d084151ad22b74427836d0bc22eaa2c0c4a507b6160420a85a11962384429c87a70f561b145fc87bd0d363afc31b836d0fb516068228972888f25540388447069b1aa42d88aa91bfe16045df84f30c3e0d32223c97107b601c414884470c0e19bc23e85a708261fda2d3c66f0ce2151431d8ced0d0e1b1a223c3db07571f843d4860312e9075630383aa80e3252c4aa897d12ca0a4403881d50b4e0f6c14887ed0fc61ef43d587730ca625e420a8f6b0cba111a329c3db1c2225e22d3c95d12de129476a8bb083ab25c44be83db03a901c60cd80708b03413c5df8aa889e71a242c086c483ab17944ba4071929601c45df84f30b623b2c827862d045e1aa470b81d50d8d13ce038865312aa25f42528413052225c41ed87cd0bca259c3f9890d175e1dd428184f280e318fc4a585a71552194c5548623000e0fb4148865712e205a432a89271176052402c8aed15de2a1c21f807115e119561ed8aed0292195232bc291000e25c432b895310b6254445d87e30f563a840f9838911c5195e1ed897d0bca2f6445e886103e60e244734655a08a24a22d3c28b0906169c4a18925029234f41c388e08b4f120c554865305160e1c2d3465392ba25344b1895f1ec217922d3c29111d6194c2d389268ca7129406c88e512e119461f58e1f09ad193e052831682af35440ab868d0c9710a403b90110a65190e4aa8f6712e118e62bd8e71002d18d63438e1c8c670e04726462f99521a4a169c4af0aae144c7ca8e1d060a164c650868705a60a8431e4627a086255230cc1fd1e8616dc2be4617885e0aaa30ac5b71db9148e291895a8c27155c2ca461187be1342307c81f06be2422305c0bb023117e672e81188bef128c17045f3894a02da0b8c80d02e220da2f7c69109ad17a66bd81828bcf092451945a58b46063a173c5a505cd095e12b8a408bcb1a5476145e3912625d430589708baf0ad45bf45cb968a093c525456b874a15aa2d3c1491a7909b63968fe0846f25f44b8860f1125085e0838016813b00ac0eb826d00a208dc04180851596085c04e85f70b4e0f147cc81090811169e01585998ba639122c7c4a705ad085e0eb802b04da08dc02880831596085c2c7826d02562f1c0a090190272008a2c7c50304da00ac0288083159617c40eb82370d6202b40428081028204ac80c8351021a15f43498571173a16646cf45818a5211e47e542ff85f20bfc46c457f973a135a084cf0f021115f6349857b897a12ec00b457992420e4449f457587a63f922b8c6c70aed085e0eb8e81193a0e1c10b4569915a0bf443f4565826202ec61a81188333166c0cc85928ac313345e745538b46) (q (ReplayFast.packedGroup 6 0xc84600895b1f1e0d84449809312ea167c27184a10201024e0768e170c3e11741178bff09ae139c2ff400991d624ac1c5836111260c2c23b89751f1e23ac34a896d10c61fb45fc810d12b631544b284af06b61a5435b83610e161fb439f87c50f621e7c3f081b10642167c351815d175607ac19e81f703da12ac25486eb02f200240a2814700ae39d4167853905160e7c2c38cd109ba024c36b8c250bd905860388163103e25c4020896d0d2a0e2443181b112561f143f6879f17f21cfc1c388bf05a2140c2878df712b614e47be8e1712ca25d418d83050b3e25e42098ab480e3010411d8163103e25c43868513056e256c155886312ca058449588eb0642129c0a483730d2a14944ba8fb300e2088c48487470d5a0dc469d8a2d012a0e3c145884504560bca0b0c0410e1a256c0b1881f0a260aac4b284a7125608ec15b8863029225c407981a5070e136444988bf02c20f640f789790bc22e8c4a5421d88f608721b9c55f141d0db62bf81071b250d3628d8d72837f364c1a34163824218cc0b140af882a02ba0b1c1211c9a19841a6896d035625c434a81690242071c11d8387117e2d841b28751112606fc20e837f0d6e1c2c3f6873f125605a44b281490312117c69c80cd1212015c2b58163108a0dec1b941bf8cc205a41a6897112da2d843cf81ab0d2a0484020852312b637dc7be835f0a7225944848e171cea0c6c35681be869b04847268121070e18cc330816912e201043868121047622fc495895b0356189c30786ad06da0d342578f950aae1a121a6c9790d5a28b40b48965094e198c4a5848f1c32015c33985390f190586386895b12ca129c4958695047605841b6834d0d5a25d403889088d0b385c0dfc1bf0d9119ce35686c911660e9465346638f2237b2330c1210cc239321b6c44902c2075636386c506da0752330c38910c5189e0a281490c4e2592329c7a70f7a3d1211dc6530476195e1568f8e85a7381407882d28ca70e0411d45e581ee03a41e0c4ad1eb508ee1e0823b008225c434a8653125625f4431865712da1fcc3f687930e7e0b447c785e512ca3154086895a8bcb12bc6b98d8101ca03c41ec8ff30bca049c0f8897485a303cc6b989650292315422f82d112b5195e495870d0556256c4b284a702920b5c3f685390e7e117c32b465f87b22f6232ac6551ac5194e020823b12e21a541e0897d0c1e393435683251256207c43181ab06ca224c1c388bf05fa194c0e38eb5071e0d646908ba9045e001c3118b0706d62b8a329c92b0e1a0aac4ad8965094e194c16b4655841207f4178cb9d09a50aae2578d731f2a155c5fd423b92e21a5411d85030782010443186330a260e047c7896d036237dc29c8ed084770104178850f0caa0f0428189710d2a218c495897d12da256c0d88f4b1bee3a943e2894b0a7214ec3a88965095e08ec6a88305121225e420986ad05562b7232ec1071e8519660798d628ca737a475a42f18caa140c28d86531c9a25f44b88695103e25b40d58df716c214e41c38751117e0bc446e46558082144c4b886530c1e39344be8695103e06ac1c388bf05fa3a3c75a46538782218a313c4af1f29185e08f80168c2b0c0c184808c8bd3020c5e445a7810a02240e14445962e2b9458c443f942e10fc2228a148a57157c36443c1870a0f02223c3a31bfd0f061e083890b4e24ac4b88237000e393430384470d1a15647c7444792fa010407680070c0e2ffc26b84e707160f6482784ed117e25e417e84471b5903d607a80548987051422f43c1898601041c48cc90a563934076897d0b4e181c11b800712da117411784d7072e0f644bc83c1129603d47ab83bc87831f3420984150781169e1c4897100823934600852b0d5a332426185e9094212bc4be88eb071624ac4b6895b12ca13b445f83210a76185479d8baf12ea169c4bc45e99c9a03b426b83d917fe140c2f480f51eae3e64349859d1bc917a64be894b12da11fc3298f4a8a570e247c744ed877623aa0fcc28503f20a02261c041056e0e24726445d8d1a1562228c68d0d2213b21ddc1f3117d0ade7f482d901da144c0de84d90b36165401984510a5617a2116c0591521010611688eb00820d6c48482ad8d5a0e74363427984f219d2155c6610d9a0e3c1dd42978aae3542116c381008106fe0ce815f097a11720dcc5571f2a3ddc299415187b62162020c95500820adc20e8041098608b415b8151037224ac1488d9f12e2256c4b6897910c6128c7528ab31aae11f41ec862708a623ac20983871d460a3445f41518852054430b836f055a0a5c0df8bfd055506e62ab848f1c2e212c459841d0a3206e4365866f0cea39a41838628856f0104495822d05220e2c1c4836f12e222fc4bc88eb051a0c8474a81f319961cac1d982b686df10a40a88a0b03ce1a1c17786c6845b2554148804106de25c465b822d0fc1185e04580850112185a116c7831296256c116896c86371b2c36286890d0e1ab4298831b0c790dbe4958041052219541c3836e8cab01044758e1d0d5a3e321b7c44906c622fc3f6873f12f20a341b744498aae387431a86cb0d121ab431e831b1f290dce22483728c2b167c3518c268b070a340c745639a2e14ca261c92b00820a444b8861512fa255432a896d0f8a1f8435b879f0f061cb432c85390ac6367c4ad8583073e130c23e886307b2) (ReplayFast.packedGroup 6 0x1c6418880b104a20a440d882d104201c4408489592ee0b82448c4310d7d223e4f08f3313ad22361d8801691170a8c31e488990ce26544978981049a264a442c4311fe51c164d4883310ee2714382893e909f406c427446f9352248443b89c508de24fa440cd55132626b443389950eba24ba43ec4270c8121ee750882c829b0534298485d90ba236a435c82f133e142c4e545f390e620bc4cf85f31381217643c87cb02c2264242cc3db1351213e4e08def133d121e43b89a9138a24fc4198487139d17b607f8b9086eb14341ba87210bd9093e504824f0ead11d623a849a8e97218c4a58955103e1d2c45f417182e2287a41bce310c75209e2d88ec6903318ac2ea48158b521c42409c2a703d120264be894b08fe25b2318cb85171a18c45ad48058b5e17623fdcc4b11b51fde41288290a8e20d23fac079024e33523f8d0211fa218a23f7ce770fcd1fae5ea8d528fcf32a431e425784ae28ac51a824b165d095e5a3825716491f7e01b87348fbb00dc1f942498fba09241278a4c8fbb29041308b468fb3004c00780fa8faf0f4400b45cb8b961f5c12887d88b97099c12785cb169e18c45a547db84c2096c1278b228fb328c451f47d794b2292c3188a608fab26e44e2854713c91f3e7748ff10d911f3644b841511411f2e41a89d1035a21e223dc28d118d102623d8409076215ba3e4c0d30a3f18242cf851e840335247cc8e14814f392c1f28f71122e00c42bf820100d60214053843b17d91f1e425848f203e066461c4797895e1e5c1e385348f830cac1d88f988f7736743dcce6f1f610b4e3248de68557144c16982aa8f6f05246b747b582923f7a3d9ce4b1abe03940788d488f5f082c6ba8d6a8bdf17bc1a3475181e61d423d6c47f173505fe6ae817f0ef11d862d487608f4b0ca419385d907870f84786439f873e0f0c71b479d908a19d2354c6a901921a4a3cdc621109101fe03f820b0d1e24ca3a8c3e50efa1ddc3a884d68f331bd45d986f08f2f12bc7db8e748f2b16a47634791943a176a3c7c51d19f11e361f18f9a8dcf1b9c07d478185d208f23bfc20b02e50a665ce82991c7d1df66af87231c951dee34c8d668817102c7b640c98d1603223bcc48f08b515861e485608deb16b437a477789623d5a050c64d01410da6346836884471a54111418b896a062a3bacf81164d1dce01789168da31afc21a808902061b42181c3030501032634880c91f291dc604486c08edf1a4c39084cd16351db62568df306fa03a47ad406780ce00ea3b5ce6f1e860f443024769864a044c25b8f428ecf1a447ab83270a4a047c7cd40dd95ea2b5458f80dd14b91d8e25885248eb308a43ac47618d5215f23afc4b117651d76253854705ad1d6e00984348eb30a640f4475795622a045088ada86970f6c1a547558d1a40ca2c1c3230b051d2e02c874a8ea312cc5d940c98aae03223a7cf650b2d032606486c88e9b2e7403d474b81a600023a4c32303ed05662bd81590a691d1673785fc880f101c2ff47438e621ab4295851301291bfe2e786fe8e7702ec07d47398612012c1444735817e03ea399c5a90bf91cc61d18e2e8e5f2e7426841ff896607fa1dbc7fb076d0b6616c87f48e53038c6a441ff841a07fc00b4727973a1c5a392c13d0b251c8e2d685af0a491c4605d8119010e0684388471f818e364a38ec233042d1c662d385968e2f0efc47d41b78b5206da38ac495091a33f20b6caab15e605b458e47139bae18f2255cccf0955035606a82388e2316bc11c803e8e070cd480582168e03181c1928efa8dff132c34946fd820e2eca37bc6070bb617541f58d488deb0f842e946f3976616b412246f18bb60f846a646ed820e3522245c493091602320e4c08501120722373cbf3017d14ae35683a50a550ade1c282b68dcb0e4c77146e3882a3cfa370c0d905c11b7e5f984b88da7177c36946d98d4e13f236bc54103622e5236ac015001e0852368ce7508f21afa367c5b90c791b0e0f3863e8d8335c47fc8e748d7f12bc81946bb973a1a4a353c0811e511a862578692851f0bbc147468587460232339c4bb097a10d40c985328cc7003c638452581ee1492330c65709a613441ef83be8caf12c45ce83bf07ce13622d9c5b50d1a16cc1df84d283a3114c0e884568bdb0df42f64633a04a134a313c607109117b61f88d02850700e414140f581da03d226ec4af09b9161e05e81648abf30c4143452581d2005a273c4a3016d138e083837b031913760bb8cbc898715ec0c644ab81762a12254ce6f0ab10cce1998fc8894b0e4c2a08b948733089c0fe828486f7082408e435b973a184216dcf3312f108ee4848971001225fc11d896d12561a541cc86a106b60b6c3f68c4312ca256c39f85390986361211dcf8f001225fc49589710d2a2424307835d112606941bd823b12c90dee484832307321a841c388bf0fda310c665873f0a7225e422f8b99028a0a2c7278530834b144c0d243758a1a340a1b9c4310c750dc614686be86b714f462142f381e63812168c0f30c1d08ee004897f06461a844b88955052212945d587ed0b421cfc4bc8483204507de146804083db079415441638362058602c809882bb1a546f2409396ea15fa038c149094e198a020c415094e05241ba85268013002432b8381001325c40b1881f04760104038816100120e3445f892b11d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab445bcca9110f1a4c81c8227173921e633d88e290bf10a431d868d10a334846b0484d8b62412a360c04308a51aa60838ca88c6b22f476f88b7118a3dec46441598af6056214bc5391e2908f614b823c82f703243098e1d068e1a240bd8f948a4f244448088510292149a11ec5570c6a12bc46985310d52188c11e8283820605ec7fd884c847b35c43608cc707e2021c45d823d0505216e5ea80ea8c971aac65b81d4852f155c31a82970c963c7240ec28d10611fde1af881081af035c81a41b3835606ca3dfc9d51312274c4ec87bf137d1f7643a86eb139913266f78f6109911e364bc864d12e91e0665486a08c6713443198c648ecf252c20a89648e9f1a5c6f347418b5607a43fa415582aa32a22f9c86b0be51cbe4dd8835135a141c36747198b6a1d62367c87910691ad628384e68b072694463892f1c92244a288c0d3118d028e06184fd08ae028c3a744e9905a26644df8937166a21c2234c8351016206c41487f702921d02208c8311066191c41a4407875e134a016c3a10821007e00f802d00fe27421f9c48f08b6286427e43a98c422b0a00fc02d003e27441a0c20b12661a3c1a34151868e0c9c3c0411190b6054442f401f805a007c1a28111006e274418fc62102b60c7a11dc7d90fb904460168381068a05cc11d401f805a187c1c083870712238400f83410222269c105820907da0fcc1e385208683248c1d4851d038e396440e89431625007e00f811108d20e041a0820b04750d066f98229868e067e194811a82230e04016861f177a08ea00fc22908d200b40c884d3110e146c30f801f03fa0d046c981110ce2187c13584071089007e114846907120e041d48387005a23844918191038e39f44a9834706521d9c0cf8e031272007a234c343006e03a41e08f868453240c016861f06860d1407480f703f208a403c83c10a35105e72b8ca90c7510060cc81c30b350fbe7e9831680f303dc397402d80f20e044918719070e08ec105802d12f20ad44ba88bf121224ac2d1858285db167447142d1978609fa03cc38112461c641d483870476082c03c8bbd056a181c45f897d13fa379a0efcce105da0fb204dc3eb0f1900b61c38381082e16ac04d8347064e0ca4016409b882e354c01b84170b56026c38c82d1070e0e241c083c707de1134211842903be2f7c2cd8597027e146427487de83bf16ac20081e10c7a077c14e827f1176321c5e1859b0b2e14447b244018b5610044fd888a882f026c38c83870702188c1f68417068e25bc3ee409b8e320b441c383810d9e026c31183e507d60f8c7cd8347099a266c2928693138e1ad423488368d9f1c641688417068e03dc079899b03f21e045cb86ce882f0e1c1c0868f064e222c7e98417050120fe6a485d88e330e047d6823a81870f1c41f80c30e3210ea4cdc0f3099e2f7c4cd4953868e1d9c1d049038322135a3d2c08703a6240a36cc91b06be20b230ec937051a2342176c3f30d0e059a0acc4291aa205645c386d885a30bb416845d787e22dd4093896885db082c4e842d185a20bb41a3868f0f4a18744d583810752175a30ec38705da0d1c1c0868f064e0ca430e45738e1e1f94027849d08ae020404286a707be133408181ae893b1c3c3f2845a85db281c1c0838712a6281c4d5834305a20e041c3838913a216ac03c83e907c2248c50480e3002e283c0f4829d05da39ec1d489c704fe18ec5e188bb093a10a42b98b1112d90bb61c48a0705a2274403c80cd07b216ac281863b085235541764a0f972e1f9a504c5ab0752071c28e8e5903c2222c7e98022940f26ac1688381075203cc3be80f701d2188c0fc8b970fce175e49185d693bb26c418b87718166116a168c38107520b4449189a713b90e861d08f9f0ee23a72168c2d1068e0ca4193868f07020e1c30ec23b005b34fc30e80790802253c445802d13f73f4c13f49e98802253c4f3c04904fd0b461c083a905a2248c4d589dd892e0ad44048b7893a30e0411d42d187020b4411d85ab00f200dc1f789cf878e18ea4e3c08b010a18f418b81df04fd26ae1c089a79cfa08ea487c90f125926864d289ad1ba6267a4cecf2304fd266e3f2859a932324a43fd8b7c921f243c4618e49131925ee7c9894088f7269423d892e917b22f44ce899a92e7082c03c496f8b6e059e0b3887c92d71f145ec87ff12b925a62db863a92cf355448949478096050a45ec9ab1342269a176c99705da265429e89ac90c3251c45e807d10c1258e21883d685db265c43389ad05da244a4b0c997135211fc4c0495f8c46001c15a8b828baf188c00385d692bb24dc4eb89d91ef6274a4abcdad12f1117e22f89950292219a3c0c2890f020a124a9c90912fe255449588bf1bfa25e24a8c9311fce232a4a7c079129b049c31d427984f219ba215c77711a63fcc2158e9c929320cc417901d105925164dc89a909ce21da43cc9bb135a139c43c49438356215249cca8310a9228e0438081114524a65ac8b6505622a92493c59f11c524964ef89cb0a8226d2486c35f121d241e4728864920715dc2cb481d9cb2204440d8817106227ec40e401f9036205c191801f1022206c416883111cf1a5466548e5925a243c129898491c71a5477948e18c3e40842d88a9f1551025e093809691a7004c44248bb810e020418b485586be2152451c317208d227e6f88ea113b5) (ReplayFast.packedGroup 6 0x21b442a891512ee02da03dc08900020e1c0e3867307f201c442a81b3121a016403d883d15462a2c1af891f051a24121fcc20b00f70d1c348807a874f1f64519425383aa01c4129890704460f6c4bb84c70f0e1c2c42a81ab11810c6e34a88e4811302240044173967a05ca044c0891f0e0c1e295860a8083205c44a8679134a26544c98981125e219c23d8040847b033410585191eea0d3c5de8273033f2a4c0b0c8cb0bee231a044c20b068e358c34587ce80030004192819e80030004004820b12e62cf41a3400180020e1c25788d301120c1c066902f01d203dc7a188bd1952058431e8b9707f1058611e81c70ce6058c42a816112190c1e0448001095e234c1a38d7104120fc2044c38704161fd47c383468003000404487d914da0022044c00101d203dc45e8001068a000407480f719520e1c044863d060e18ea044c001011203a407b86230fce2e5c0fc408980020e1c81780cd041616ac6a0854512e61fd412984cf14a602240e385a702c507564d9882d09d2141c4cc400180021ab41c381d480030e1c1a3800104160e9c3e74001907a082c0f5831b05221f843d4887b10aa000479c42df905a26fc4cc858905bd21ee419887b105d205e44a87ed132a26944c0899f0f7a3b821a5c34b102d24561af8912916b241448d88b5122a37b448f434b90360c8c1a54223922626544c9899f133224bc2c18f5f06461d1c11148e597ae1a962e38dad0b3e276a1a5c817104220bc41288230d4a167c251834a90db20cc410882f104a20a44158831094e14ec2a9425984b21b1a3fbc1b310d221bc43685091dc91d6e46588cd119e313c77246738fee22d22d3c907038e21540b0c1b302c11446486885503662a4455f80590a2114be2ab85a70ce606e4297875b03250006069800104a601644724667908621d4439866710e12626439860910e1058e40888211016058c41543a19ae2155c1d0474993c2263c49089b911b221dc4e28749127d0e9e3448687074e135c5ba8cc7129916264cc850b139102be4c489bf1366275405789c8816302c42c488ce94e3278407c89d694df235c07c88d087430e84182451f91862354463851f11a11f2640888c31086231c72c87c911a129b658d89728aa319946f380b08a8b0f8c4b942539172204445a884304a62332237c57908dd0e9e007868714a6151431e86cb17e20bbc1d380150aa129ae48b802f008601ac22980851da529a6801801694cf082c6b180370efa0e2439d4a659a420f5223ac5390ff910060448f6508ea10024e3c1e1111620de043860a858700dc3498735017e27ec113810d13a207a425f83ef058602cc60447f58416358c4b9803707120e0441b80f301c63a9c2b387f4906f0c941058d6312e616ac3b786ad006e35041c48b3d14520f8c2928837010a013c4e34a6387c61492530c09b16ed29663908e5294af1a2c31d80c9201e1b1215fc41d0c760dfc7184089857e02242354a539dba18ea1ccc0171e86089c5208398949b3e9c1ac499d8d660c9400b8227133a0d62525c17510250d6e07b835b0a4924e607b80e91271291e0798d630eee1972522c38906c61782520c66d04fd0fce51f83f30a9b0c3c2a64a3f80d602942a643758d660dd251dce131e2e346a51cc6ad05262fcc199418b9c263c5c0c54a3582620a12519c5bb1d791f1e28d848f04f1127e247849f0f8d28c610481fd064a04242db81131e8528ae08389fa92c715ec4b14a078412281a430c8e30b3e218250bc6b307120e046b181e10eca159c115863f143a124c08a8c32933b045417541c58c7e071450e4765864a0e243b28a16829f40e4344863b024e13440a7899d143d28a66b180e901ee32a41928389070212bc4698525044e07a414e8a22944b18ec76e8433011239a43f44a2388361fa40d18d211ce928863468d211e3214c250fcfc90d0e18f250ec67504e619ba50cc6751362077c22d49fb9952059c00b49698ace1f9a448c10b0aed1c9639285968acf2ea479189d0886332a44fd8689206610c42178449802e089c73d810b108a09fa20dcedb1fda14c21b9cca906e6005a0f3cd630d5a1b1c3988381064a0dec07980e30fce26ac5d4900703ce0054086841b097d0c6e18d81fd003e192c0ea84490d0e18f46da8db717e2020c04383891eea070c011431b803e32dc7f8831a860f2ea427c83071e46005450c44f98cea1f9413f43f981ee03a4654863b0fce0e04448831b085e14942b3829d108a02341fc8674889309e42248a1d03aa13e434389690c7a10b46da808701222fc43654a1d891e145227cc1d5038a13e2224c4490a29286676e84330d960224734441b863610bc2b38845083501e607480f7002e1c8403c4a17864a0d646b183811862274250ac6230511284e1138ee7142322ec7eb8c31007e07a21d1c6ad07463142507c1fd041204240898ca889eb13d42354a0984563f4c7734a07820e27f60fe857b110a3d0a4fdc57d044e3dfc0f4455b8a56156c23549d38d5a387420e8d4293a339ec13f49ab9952005c714863a934f1a4c26b83cb0b75254e079857f020e105a4a1c49d13ba0a2249cc8c5002d248e7b284009203358c07980f702ce24020c8c1910afe1a4c5f981be922312bc35089111e2e40ca488c6a11ae22fcc6c949018a4a089c464c62303f123161ef8e29008d0db6356836c917b)) (q (ReplayFast.packedGroup 6 0xad40038623119210045a18aaf17de133c5af8b83056616fc46b88c3119622e4421824d119909f600f80f701e603a41c383251a9217642678a630802089c0f480ff0ada071c2918a11183e2daa129c00f0002007c6b1820b04a609f218dc225136d09f60f586430391094e000801f001e358c105820903fa07ac2bf83d903930c6c088c2830f7d025e0038623140a25aa020c2910f8a1f8c3ff87ab12ba094c54c8ea104f9003e1d083450002007c1c383a1205e033404b87f5064a0444006800b001e04742b38041038a287a088c001003e0e1c3fa809707420f5c39d80e3022225a20b6cd9f1101044673d801f002a0e1c148873b01c632a42c3902f019a0e6431d84331dba1c9407f85150392367c440816d02210f5e000801f07420e1c81780cd012e1fd4311804101c632a40918a09050a0a0402583168083146420080408743000400f83871ac6082404b883d0e961aa4000801f070e358c04b883d0e96041c000801f070e358c0fe83a10fea025c10483d720a20a8c3f343d783d60f5a1f7cbd905050f5e14886070fce0a2c43089708743025c000801f070e1fd46b181eb0522001c3e287e312d61ffc3d58a991b1e25721a5c695196506762af803e812f000400f8325016203a407980f71952221c1a28096829f148c0d98b1c812f000400f8387016203dc07980e919520c94344819d002e025c31d84d1085a146c0a78ba90fcd0b7e4b8897f12b6259434a82bf8a8e1ff2141ceb313b1053e0a787a50546287a0cec015044e07a414e8a2482e7048c44580831fa63da2091c2270456222a058c01f070e1fd46b181fd0412175c4814001870e0002002c1c71cb2147405b81b3162d000600080050162002208dc3251ac607f44d340b18d56082c1a0877f0c4224cc01b815b0d1e298c6824041824602da002c00902e6001400086ab041601046b1841d019a40bc363838f021a071c243851d1cb202dc0d989f3016232d446e40418002107408d820b000a01040b9849700020a0c07780e31a920afc00a8497050604c40ce42bf84163c82141d02f019a071c28e8e590fb22cf405b843903661114483411b8002107410583470d1e175400080410bb2102c303869102e61aac14185010a72046c237428384160d1c3478001064e06740b983290d56001434885d9081604e43c7419d8d560964451827f18de1b1a0c7c20b0b5a16bc2928d6282e7000400484ad041605cc07480f71a9229842ec4173868e026c26b41238522121c16f85f30f8a1fcc3f187c90c12167c3e987850f562e6c0b989610a16048c4c341738992147c4b08b9a8083000400485ab057e25ca002c70d00030e1c0208005000203cc077800904160ea2020c001000a03cc07180ef00821ab4192819c808305cc1a58001000a03cc07180ef019a367c004820b0082088c41f83d91a0a259c6aa831d134a267c497847b1352168c3228391031d088e34486870bb240cc7538126808301043a44173800a00040b986ad064a038c07980ef033b3414004820b107d05ce1a58001000a03cc07180ef019a0a0c3a48223041635240b985d907b2341418e8979033a168c322888906bf1a5c1a6c9771d8106760ce893a82e7082c0b98d768697000400280e301e603bc004820b0b5625cc753894e8507155c14185310d123872149c93b10e62704242891c84fb21644c742538fe61f8c3c287ab0b8e19fc2cf84c7133d00160028229864a35ac00440898c3a2752002c005011208a4004422d895e00b46b84229841635ac348868b0d1e0ca42ec8ff31f3e1b12044c08903ef0d04004419d90e626d44e0898b03ee2352044c005070e02240ce822385221d2411186670fda1cfc3de890f116a08a41ed8ec3127612144e0422993aa24dc72488d0833b02241c38005041635ac3a4868f0baa05ce303811a82c7267c2d18888823725d445f895512f219143a740898012082c6b5809b0bdd00161c380050fea002203dc963002d01ce4da899f0a0a272a002c00900e60e1c000820b0b5635044b98d3f1ad6295c7538beb0a2a27a41f7827d000901ce0048973013635aa000c089000201ec03983250d5a03243ec81e102360b9421a816314721b9c005853f015d058e10587551265046e03d800100e60d8c19286ad0112032428b8d43019a0e1c81780b7038e09d4004820b036627cc5828a9115fa0acc05840c98da238a435f408980f600040398363038e1ab41928d6303fa082c1048911147209ac4e98517004615f41d283d517e6057a039c073011203246a18517070e071c066902f016e19cc42a890d036608b2064c07300f6022400084af0da203a407b86bf002a049c64b40b7838e058a044c07300f6000429786130a32155c73a8103033a1b2a039c38700f602240e3834d1a86145c05b86d906961444039800b023502de1058228811301ec00080c90a5e0d1c309820b0742146203dc0b7019a01ec3568001070e0c9413a808904a607843ec8bcf0d2616ec10581730a2e350c2438895102e11ec4fa425380f602dc356832501d203dc14982270fae14945ce8e290e420f5c2d68008815f1ab478c86c8813301c40e381b3015e1a543f687f70eb61ef404c8059131e262c49681a9131902de03d83250002358c1058a3906a638ba03dcf870112000403d8387016e0d0403882530446034c42a40b79a86) (ReplayFast.packedGroup 6 0x1b9c0058037005e02bc22d8459074a124c6194045827a0544356817b0002065c0fb832504ea08a404c80e301de0d14356832519c208b400b8e29008a0742116c015044e29ac0f44229827a054403f800114ce1dfa0fbc325000203cc0748fc903cf089c49c4197864a0e8c35686c7074a065c0f3860a832f122c13c415182a204f403f800882f707dc09e4151827a0024000820b01ce0c7a09ec387045a04f408681508213042400b89fb1e2e0f2c0234151827a1074116813d02a200242c380e301de033418a870d0686082c6a485d91dde0f64250892b02f61a5c4898867132a265c1c88149036227c40cb89ee82f71f8435b87830e8e131c22f891282a308b409e831504a60a440a881eb083a1f8c35b87ab0e8e05ea09ec22d027a00041e183b10452002407980e306f61ab41928001041635242ec82c304ea29a21e1c13d0d5a08b411480e301e600241d4c37b064a082c194cd49064f29642ec4229845204f2191c93b126e3a8449f429390ce21a46c6886e84b326bc6c689bc848f264c4ca8c55132d067649789311b1a24d20bdc247052605ec0ce424790ee24fc2bc8921048e27120bdcea102f626220cec293033a363c438419d8526363c0bdc937123612144df41518c460d1c193868b04b20544140804b033904f6004822d0002082c3a88253019a03bc0718329074e04f46cf8d490bb20f646aa8967125e267c4d489a508f60e4419186450b4904f607180ef02f6155c09e8d490b2e176422690330ac6351429943a78b56282a194c22d00021d44105825301de038c41f80cd07b20dd419487e10d6e1e0c3a38583074325dc263432987b20dd4066832886eb1a5c4aa43298fc21fcc35b87830f261d1c6a98fd108260a2c7c48f5f098e3e2c2934253800235ac3d7832706520f0a116c009045a183c356800104161df40c88d63083a1f6412982dd94d61762129c3e90e75075614881d5047a07145eb887b1b1e24ec439899f1382406c59a422d845a082c004423d90ee34bc41981ab0e0908b63078d630d5a1b1c1d2860a84470a4424381c90be636243f041c9905a162427441c583aa2624304893b133e270480d8b35105d067668786c68323082c3be89730b560f841f48735068e1a3c7cd83e90bb1044643a893d1386269459a8830817b1a1c0f440018712000204ec09d149a013a05bc2b514be04a46408b2080b73eac4d0400187020002016cd21021e0532007c10f0339001600f84af01e6234c0748f43145100060078001005a001402d40b1864a07840c5405b803e0c945328e12800b000400f8387001e00b4058902f019a016c3fa810d07da190c0028fcf022a040a058c01f064a384c25a8d6303fa082c05886df1e2e3fca058c01f1ac6082435983250226186202dc001003e1acc0078325062a016c07480f7016e032202dc01f01620642016c001001e007c016805b017a190c14881c9022207ac0e24111839200b4000801f001e0dec1928111044e0d5c69083d50af90446000801f001e00b402d80bd0c860fb40e4895f02221d9434490331a4239ec085853104fe11e442241c9805a04440718001003e003c1bd81c903fa0dca0e4c02d0222038c000801f001e016c05e837b070e0c9421886231952048c73d82848223000400f800f005a016c05e82910c86358c0f58111038b23944b84111803e281c6b140bd86f60c941058d6b01c620fc1118d0480b7003c000801f064a03cc0588d6b045900b60168f7500b6190c7d0802d0002007c1c38d63107a1d2a02dc02d0002003c00f8387064a082c3fa8347205e078459e82a90bb2110434380bd047a3f22016c00f0002007c192802d01d203dc02d80b701921a6c4b883570d2a12bc511808702061fa4298838f0a72310c4bf40b7803e27f4514405b81ee03a40078001003e0e1c10587f50da20f8c41f402d801e12bc000801f1ac602c426b820b0059010600f83450ec9003e000801f001e04340008111016e0fb4321804112be007c1c3800f0d66094c81780cd039207ac3b2822b000a153402d8a1c8083094c1a28001003e0e1c00786b3016e044412980cd008204343ec81e10eca159c0e24041803e0e1c14886430082001c3e287e303d61ffc3d5876512ba0b7409142538002007c1c38d63107a003c05b810d0e950446000801f001e0434000801f001e1acc05b820b0eca086c1c38325068e03343fa8275069e1dfc2ec8bbd056a1674303881f031e0444332847d04a61542088c9e510ee06ac08842538f8a1ffc15a897f022213fc35e418f8d2e11ec4fb41118f8a0e9c3d8869d0bd502de1298001003e003c18a86b3070e0c940c880cd205e063c088869506ea071c05b885d03660e841d3c93b10e606244e043a192f2252c371896485bf007c4ce87e50731063e256818f1f7106461928d6303fa082c104819084a7000400f800f064a02c40b1ce1501d203dc654409983c20e9a007c00f0002026410582de8133003c00082df0132094c0b1877f006e0ea20b1c001003e0264007838704a640bc066816307b2176474986870ace1d9411e837b0e51058e15a897906be058a04cc099068a094a126c9230b250266000800f04a603a407b8099049a0b7e4bf89590f1a0b7a0a7c0ff0ada071c0a7427d948207e2126cd4912650266000825301ee03cc007838704fa0444066902f0132))) (q (q (ReplayFast.packedGroup 6 0x13e007800100821ac4192822f009e0dec083802d0ed61d92027c00f000201043588325045e0d640d08fad071200241d6808b0aee1464235400f80820c94000822f0d620d640d08fad070e0e24690800f0d4212bc1798e750b3a16c41ea828f1f2a14d47e4860b120640347f68fa71862104c227800b1ac60bac0e9804f151207ac303805b00ea01fc2e287a70f7a18dc7ce828d07ee236203fc87113ae2344044882d03560bf4581407591ae2784418887505fa292202dc937127e25041fb893c801f0694007404587b23c1a007c041071200043588325045e0d640d08fad070e0ccc7e4860b0d1a16d42d8828f0016358c26b809303d60f64061800f1f4e30c404e80a303862a242478044801f1ac4117835903420e8c10f847719fa003c0528f3d0e1e2a24022c60717b229bc538887113aa01d44164041803e00b60048fad00030e04000400f9eba115a000c389000100161c9837080030004022801f070e0c940078005005a010402d807f03fa030203fc01f0d660c940008d630eca089c0c5813d0dce1f640a8405b803e00040738341021a046a020c045003e00b4002800f070e00040868a31142d00b60168345005a03340208005001e011400f8387064a000403f8291012e367c3f087ed0f062fe40ce829300b6038c0778099111a089c3b286871cf6292a04cc895048d016e14887e10f060674367805b07260b842fb868312a1025e1c38001012e03bc1f9407f805a0014000800f01ce01fc39d402d80820014000800f008a007c1c38d63068207f4104829107e6367c01687ed174203fc22187f908fa09e2016c88d0af600b2020c041068a01040028001001e011400f8387064a350404c80e301de27ec00a8a191cf60e6204cc005001e3504148804500820e1c0008277012e071c28b8d9f0ada03fc58e87cb076a256462140978a3208ec0bf4041800a00040078045003e0c941c38d63068207f410481df13f628ac28c849f02b2071c28c8f750ada03fc5698b1d024a207a002c00f008a001402080f701d2000418a801f0d660e1c19288c505bd010600284ad008a007c3598d631462025a002c005068a0104022801f148e0002002c005008a007c1c3800f00020c946b180e901ee03cc0fb8687013202c41ab827f04fa0c3c4d884fd024e116a058c2271495026607980f70ae6266c24e4005808a007c1c3800f00020c9404c80e901ee03cc00289fb195222dc0fe822703d21a6c0fc828b08d213e44d8866d08b6133c126814e8133011400f8d6303fa0824000838714560106022801f1ac607f41048b9d09a600043e3800f808a007c1c38325001e0ad402086b304ea02dc0c780b103d6082c3f087ed0f522e844ae8007013102c608480b7008a007c02086b3001e000409e87d902461b9c0588151806e1dca091c0450082042400f80b70d661d94115813d070e003c0008123096a106c69080bb07fa3f3c37881c71cb209cc011413d821a007a091c7d9023600dc16e411b822603ea084c041008a003c00f8325070e00046b181fd0416030610486df021102de0078045003e0e1c19280410d6609d415a8001062a12b409180070c462d7c70a80890b3a025c05b81eb11c502de07b800102460c941c381e71191025e0008123023501060208345027a0104022800f003e0c941c38001016e03041d8809701c603bc5098016812f0ad404b40c1827a02dc022801f0082003c1c383250b0e284c1548291056a001c3118af716be3e744ac8adf06d624aa05bc045003e04f4020800f070e0c940008151076202dc07180ef002e089c50889d0816f0ad40f08f750a320aa43678a03167e2d744ac80c1005e00a455680b705662042060c0fb08ea03020a8c045003e04f402080cd001e0ad41c3815101c61c041d486870bb20f641ba87e10fda1f8c3c18ba10dba0e8431a89a882a33dd428c86cf112a280c02d413d80820d140208045003e000409180f701e60e1c31188c9044e08ac4a184cf06b5048e105877c8083003c022801f1ac607ac105804105220ad43f087ed0f522e84191895d013214b44ac8aba8133227c4474097800e188c7ba8519171d01060078045003e358c10581eb056a240c1ec8096801f011400f800f021a0264091804104121cea020c045003e0e1c000800f01321acc0868123008208ac0c8873b006e00a44ee8a1482470c940b14099803e0c945078d62801f0004022801f070e0c940078099027a054407180ef1952048c0b38f431412188c0ef89dd0501054614880cd04ee08f43f087ed038a1cbc3c18ba1109e268c3248de70ff504f6022800f0132000400f8325070e082c4b985ab07b20f841f489c702460b0c07187410d1227ec14e813d044203341ba816c827b048c09e88bb0c7609fc226813f033104f67ae8c810266166a04cc001003e0e1c07480f7195227ec0fe877d1201003e000885f001e011400f8d63041608240f581d50d52007c6b18001070e059c32e400f808a007c6b1820903fa00045ce8851008a007c6b181fd000208241c38903082e082c31183d903d60c944a981730d0e0274007822b175209ac087863f0846113c3118007075a15dc1f78990808b0e1c09e8151008a000419283a30ad60dfc245879c808b05ec0a8832507461ab4000813d032e07dc02283b105ca0d14114809901c603bc22440998d5a) (ReplayFast.packedGroup 6 0x2435683250b521e5439a87df0422176204bc00900d601c402183251b360da40cb407180e2040c021841d1cb202a2038c00900d601c404b8042813b03a407b8472812f0c943918e1480e30e1c0388043000202740cb81eb02221074061816102da07242f18097124e21aa0b6c06b008600040a5856b0e62192c245804082c301ac2ad8042824703040cb411180e21474081c70d00850326146816c813b01ac0388043032e07ac04e80c3083a156c11140c3832e01ac0608042813b01ac04e80428183044c379409d8d5a13ac3624071870e010c256806b064a3854000819703ba01c410a811f1ea901c602184ad00d60c9470a85cf09ad010e1c08043068a01ac03887310086000404e81e1018208e4785800881830e1c0608043013a0784061851700860004624817118ba182a054c9651256218c4aa8b35103d0276021806b064a02a4331809d04661492054c04300d61ab43988001013a08e460784cd100a002204ec06b064a1ab402180e91f9101c60218345070e01ac3568043013a02a4038811101920c940818e2b019a063c0008d430a2e0c4c0848161024607bc17f8b2e831f01ac1b1804300d601c419286ad013a02a408181110fb22f3c349823b14d5040e3ec85b104ee3af2060c06b060e010a038c3870192027402180cd00020c4c8178ba900e2145c6a1819e80e301ac19280a901922ea48108043013a1f64000852b06c6040c5e78d9b01820d9403840c9870e0322088c5a90fbe1762064c06b008602740f080010626030c18385170aca05c2061c837054502a6021809d03c2000405480b7906e08e2054c043017601ac35683251f910276004806b013a010c0748325016e02a43318bb3008603a40358325013a02dc0548d9b099a286a05bd02b0ebe1392054c04301ee03a403586ad064a02a43c080c88153010c074806b0d5a0c94054869309622ecc021806b064a1ab405486930ac21762054c06b0152010a04ec09d0a3502be0008cc481530004388409d808603a4035852b0231010e1c083870085025e79981108087025c0d280430d1a063c03586ad064a000404e87310c7a29140578e171bfe030c70583a50466065c05484090d420ec45cf861b042a3ae40188458813b00240218197030e010c063818f00861a3404b80b70c7a0274035819704221ab419284bf14b215d43608459012d02de0ce81c700020c4c0d281af1a8602dc312860d163e2db417f8806816f010c04b80c7000202da0d7c097034a13641f28008812f0e1c04b40c39c2e08747654097801202bc5958043032e061c0ce81af00020c4c04b82ff018506be02184b3096201ac5d98d62815f010c346806b0d5a0c9400081970666304c06380ae834b146c0cec04300d61ab4346852b0bf105c66a181c704ae201c43f8afd160a0abc58540a981020c4457f404380860022040c0811629010e03583250d5a1a4c0008d9b0b5e010c3778e2e808706bc03583250d5a1a4c05484d31a860e1c6cd8001032e17342e78211033a224c0d2873100860c4405280b308b61d2a021c1c70cee20340218171080906be054806b064a1ab434985af1b36000426981af0dde1b1a0d7c06b0d5a14ac1c38001032e17340ce8f75034a1cc4516808d092a19ba0d2c3130c1a29745a68b6d049615a20cec001025502a603583250d5a1a4c0cb85cf0151065e6b1806a831f0e1c1c0806b0d5a0c945d4818f0d1a0cca0c8ce170a522aa20c7c6ad200e38ba0c5c50f09a90606407889d0a1222920bfc6290c862e020b9c4230119025e44b8899115a22940b980970d2e37e20bdc0e301de005a0b9c8a1113a14ec452416d8ca637c201ec313039600f20b3c1db1a21042618988ab012e21fc44185690211058e49a892f0a0a24c20acc02b039505463148670829f261c4c0850b104104f6145841319a9048e4cc88711366139c4164109851a2d42073c1ef11c5026e2d4809b0d41030e24b880913f21fb45fc892b12ca25b44318c5512b50306189887f1156220c41c856911420a340a48ae6816f18ac3cc40b187b64112053c1491141028e127880a813b35b4053407f86de01fa044c08919e2174422d4099995e06040a1406b80d6026201ec03d115902660008892812f229444e850511310226678866e80ff16ac7e88d5300fe10bc04440939e1210d2044c08309323f8a03fcdb51f8a0a8a035c35d121100f645588a910fe220c2b4803c80b72e7447d404f82961fba020c675059636dc22d80390fcd00b610182110e99007e7b886d4801f18ac000c3810082007c0078001064a1abc11781131f5a1da401680090ec900b607b83c0803f000400780410ed2358a009c3470d2607ac176400f8002003c009802d003e0c94358822f06b206841d6808b009e1144271404f864a1ac41ac81a10232333c25e814c80270004009802d003e0c94358822f1d92042c1d684e301161142009c00f000200b400f856d01fe0c94358822f06b23f240cd81a100260e2405d80c70bf20eb46a585b1011606bc28d86551a8618c4088400f8002010419286b1045e003c027805b06f6041c1b1876503fa15ec3dd405b809e003c00080410d620c94117835903420e3c1c383331f92333c305868d0b3a16c400583891f2a14d42988fa71862104c29c806b0386016c03ac61f0ce1016e397807508aa10443238d2f1289)) (q (ReplayFast.packedGroup 6 0x136428182a112e90b66076820b1ae10a8634887a1071e138462189ba853703b400086950542140c26c83d905ba03b46b98c010ada000407f8b6105361f4c47e88f50f5a23b2150cc0100021a5416c82df01fe2d843ff82a111fe23d44788df7076a1be2150c6950fc61eac0f98d8f054225d216fc00101da1a546b883d905bb411421b82a111f10b66600800105b215b407f8b610f3e0a6c47e88f51d2e23b214dcc010b7a10dc0f983d916820a6c31142d981da1a546b883d9086e23f417e88091af90b5e6838d62847b07cc5ec8bad047505de0bb823c84771a5411d42c381763f22020c381091e0e2400086590a260bcc0a580410bc10a3e3dd8e6f015106662898743091e35744258199038213f423c8577025e3812140c5130cc20cb429583a31eba0b0a13dc281050a09ac02584d31a1e3e42135c39b050907c62898661044e004400681a50d620a3c13585b304ca09bc0858f5d03e2076413d82c302863cf431e841f0b250b0e289812f0b3507c60f882270d6200340c78d0f04fe30742cd42b3845e1ac43bb84d709b21a3409c826f04fe0c5c052877084cb12bc13282b31e0607c41df42b3895e099408f832b0f750abe42d8aa881eb187c22e8559020e16d407a410381da1ddc14d83e7020e01547378f9902121e8408582af070a040a157c10905de05c40ea83ac8553187c75642a78b363b342ca42a181da187c11782850272101a14dc22f0d6203b40dc84d90d1a12c409b810b027209bc0c2864f04fd0a4e3588f990e3a0d62055c0ab09b10a4611381fb05010a3e35885130b6617f4119866084fb081412742798a260694356852b0d8a157403283a304f208147cc427984560c0a127c049049d09ce2de862c843f1ac430240b5816a188a0e8c1d10e29020635687310216041c57f829b0d8a0dcc04040b58216087c22380659eba023430a80650169067e28981a5045e1ac408385b308da09ac1378ffd0656067c32b869284df022c758426b845e1e847c8832d0e2d099625783b103e20efc30b4257973a197c2684253844e041c446424f80d203c41f3803a849b041c73280168497041c2364155885212bc6d7863b02aa0532124c21903b2330211ec1d9043108ee3f0883b11c508b6732863d0542005a114c5bd001108061008dfa844705246ef421d88522aa410e4221891e3bac424421d885218a4290420b998e3c6a0b6c68d02d908261c083fa84030ce447141fd8b66187c300845d0c6507e633f82d683ef14ac35686c51c5e157434241e787b6131a0efc6b1045e0434426409d813a37ca0eac6ad045e21320e8c2ef0c7907360f982a48393191433240ad815a126a0e2c1fb0e31070e25788d2833f16d40cf41b998020b62084c5b5021106d61ff854e835f16dc43e41a589621842057c0af1979067e1988758833b09bc20c40a18d3a02820cbcf651d1106462578fb0831f02142284187836a10820bccfc709a105c6113826482db13cc31d416187d60f8c100415fa06a35cc6c083c70da104c61f184d082230cf40bc40c3895e030a084c32d05c5040e3588bef05520a9c0f6808b108213dc22840c38eea0532054c23305c6026e7c8810b1a95025e2478724812304bc6ae407f9e463f42021c98100b2231a01ec5b10ce24144797866e803f0bfc2b4400f87120e04021806b021a003c00f8b2b0011007e1c38009007a01ac00f80430e62041c085807f01220d140af8001012e2f443878d9f150a218a04bcc1102862fdc6cf80958492224a048c203042203cc178407f80d6010c0998515064a080c108836c807b007c1a2806b001e1ab40218731021602540358043064a1ab40078a2d0216007c083815f0422080c4d58137007a155c45981b8807b010c0358001001e1cc400f8c11027204dc083810b02be00f41658893049e218a01ec6ad145a042c36280910ce9007e0078043003e02a40358d6301c603cc08e86ad064a00f403f82751a9207a42be403d80d61ab41928328803f01ac021810b1ac6003c39886ad02660252007c06b008604341c38009003e00f4035800f0466025c19282110ec100f6000801f007a1b54035832500861ab4083800f01860e5c1ac8be9012e026c1898363020604240e583af16e5040e007806b0d5a010c00f809701360d8c28a40c3800218b4035800f003e025c19281871b35026e00080f30592026c6b84097812e02a603581cd1c5d025e04b8345003d025e00780a900d6010c00f83250d5a041c06180090b52025c2e940c380d6010c192801f001e02a435681070bfa1a342da8d9309ad02a6000862d007b003c035832500861ab4083801f17660f44767401f8086003c0358d6301e60c9408e80e3070e00243568d9b0b520c9c0c8827505c61d82007c00f00d60434021400f8012003c03583250086042c3568001003e304c60882110116041c3668bb31a9215c425d8692803f01ac02180011ac604740718d491031003e004806b0d5a0c94021801f026203bc0838001070e02a40f58203001e26ac01e40a98086007c077806b020e003c6a485d4803f00240358043064a358c35681070406084400f8d490af9007e03583250d5a010c0838d63003e000404b862b1ac6084410180011a92166204bc5cf14b1007e00f800880e3144c55b401f800201ac0218d63070e007c37e40438702010c038806b012e) (ReplayFast.packedGroup 6 0x1eac26b84d307b2140c35285850776029447940578d2a1fcc3d187ed17421f8c39587ab0eee03fc0aa80c301be36b41ec84d9122e140c02b858507720af200ec0a102a6009c033810d00aa03fc00086950b7a040c1958061003a12843468b9d021605c409b81eb04920c3c24984130cee181c5d788e30b3e270200ec1530142040c0308777004e019c086805509ae1aa41ec840d01fe15b400085bd023e0b7c195865b087a048411f8171166e2b1400b8105026e023c025830f092628dc5988b3b003a118462c411f865600040f58171002e041409b804b061e0a2430380ec80c30f9c08f868d021604dc249806108b504de31e829f02e618ea081c027030d030e34a87ed01be2e840f9807680ab054c050802700ce0434000813701e21f040b480c30a86015435383df084a305c22c40c38d2a1f8c3d580e501e20434446822702721a1c08183d9099e1a9406181eb010e204a09cc3591a42300c73a4137895e02840a9802700ce043400086950b7a35cc3bb8d710a060f6409b8687141601543f187ed0fe625b43d58ba10e121e8c352807703e60cf41cf884280ab00042a186a7021601545c3831909f904de257811f0eee3e646b9810d000213743508137044e09342dd413786b2042c09c805502ea0de476d40a182a6009c033810d0002028409b80cd0d2a16f400381770fda07ac5d081e9119e236c46c88cb1dee235209bc02702a60284033810d000215b434a85bd01fe001c31180ed0fc62b5c1ec87ab09b2140c09b8d8f10e6112c4e541378b7a001c0f5833d03d222c2050c067026e033400085bd000e05dc0f580a082d315245054137895e00042de84d707b2040600380ec80cf0004033861f08ba05a409b84d7072a1562033c6b1045e041c132810d0002019c06680f102020cac3dd84b1099a062c0c78c17122d062e737822c82031a543f68ba10fc21cdc06f807703e6097c4954067820e099408680ff0002061c423810107ce019c73786070ab1040608681010565061e000838c82a708a40a941839306261c496886518aa26120bbc6950fc61eac6c7823b11f105160a2897482d30394078861f0951054e0138001021a1a543f68ba10fc61cac4b6895b11d625fc4a58863117e1be402c81f307660af20a2c6950fc61eac2768d8e826f1ac41178107050a01243a241278ada03fc4048b88820704cc6c040a1821a16f4311800701ca03c406680010d2a09ac10d8227045603b41ec8d81027e0a2445d831700aa1a9c0a283050c72104c3ee897f014225d2080c1eb0d2a1f843c5818b09ae1364250845d0a06181c43c82a081eb12c40c240ed8d2a0a6c82288d480ef23fc47a88f1044a237a033c6950fc61eac1c783d90b86167433d8cd91886132c47f823d11b50156257814c804f0e2c01340458d5a08bc302402784520114013805512da03b4600806701fe25940f580ed0c0e1a543f18b610fda1eac3cf8bf91e922ebc209806f09b2140c180406f83d600042de83d9072a3c6c2ac81d90c821a92033c1eb00021a542de8d7109ba05dc1ec83950d6201dc4724055804e01140008c0100ce22fc02a80ff12ca01bc4b680f5173a0e1404d40f581da30045ff84d70a060f6434a87e31bee1eac05281f30b8e167c4ba40a591fe23c41da8ee280df300407a810280ab03b43bb80671f3216f42578385020e1eec02a8006804f03b434a88bf004e07ac3f187ed0f563d241c285bd000201bc2588c01030a25d42cf88eb125625fc4ac877a80df03b410584d6804f01140808385004e181c04d8b9d00920a14117860700920a2417a828517521a543f1872b01da0004037803b00ae05a415e406f8d2a1f8c3d5868d07b218f40b486a4804f03b46008bff09ae03fc4b685030c0e1a546fb81a7004e0e140cd402783061084013806f014a0a22080c0ed180216f46b884af16ea331c4b68101024e1e5a080c14518020e14022860700021a540808137064224aa093c535029a10bc0938087030d04060768d73180212bc1c280010d2a051409b81010b3e25d41178152826f23fc47888df0a82119a022c5bd0012011445f40df9196236c46686e5117101161c281b901be07b416c800103d603b43bb8c010d2a16f407f8137008a136428182dd044e3e4408583ad011610ec229847d0ff23ccc4e642dd9d3e245a0c2c6910d1a1a2411787a104de3ff209bc68d00020b8c16e80ed09b2000474f810b026e0612171c68d05bf3c6c16ec1d90c790b660f580ed0cbe135a0f6c38500ce07b404d8b9c80cf03b402483e700cd026e113809b1c7d07b60f680f5000203b426b83d9053507d616c869283db3004000810303d315b42de80ff0c462d040b4c1f311d5037e07681b9000235c41ec80df01ea0a6a0aac9e3063624f202ac0ed1ae20f9c3bb8f99020e015411380f51ae605543438a0b03d23f5c776415581da35c41f384af1ae61ddc60081550d2616ec1138359083604e40ba40df81da06e41c28d7107b23c1c0768d7107ce12bc60081690982048411f85bd0692040c31181ed0d0e282c15a8b4315b207cc0fa80df06ce1cf437d41ed81da1ddc7cc80010d260b640f682b516be2d0c47b8ad885b316e412641b9845206e214dc695086e411447c41b983720a6c45f41b981da300400086950b7a07ac16c80ff16c2238c5ec87890cf619fc2cf83d90372)))) (q (q (q (ReplayFast.packedGroup 6 0x1364258820b07e2012414286070c3e0512019c01d0b7a00cc01d8057016a09e202bc27d0a260694330810d03f616f41c5819f0c46037c03688fa807700ec00e86ad0a2600cc2de805701e2017c11383bf173a13441e583510edd017e00e851300761ab4362855d0b7a00cc02b80670a56185402f8623050d019e09d80ad0b35017e2de801d006600ec02b80f10d5a144c29586c50aba1854223808d00962a2413f860703d607ec12b40578a561ab4362855d0c2a23ec34884b309620e8c02a846d011a08bc311873880770074019803b0a261a542de838b000e188c02f80f100ae00540fd806c80af2e7402b84d080bf144c34a84d900af0f641d540558a2623ec26c84b108da279c1f8403b8b7a144c2d9822f021a1ac401d80f1013603d402a403b821a23ec1c180f48067007401d8033050216f415b80570a261984113803b0002188c02f839b050d017e289866100020adc11385bd00ae188c13d81dd03d6001c086803b05ea22ec02f81971a1e0c5c7c8808b1fa613442bb82b507b22e442e487d480bf0bd42de80070a2605a46c082b507b217244be4057821a07c2019c5bd0012007401980010b7a01160038144806700ec07880e51cde08bc08680cd056e00042de8513008a015c02f839b0065017e2de8513021a08bc01d80f101ca39bc15b804500ae00041cd8001045e16f4544827f0c0e07ac10c81d90482238a02bc6b1032e343c7c880558c661812022c4af03223c0c06b403b8a2623ec3448691007614ac36283a30aba02340e089468077144c26c8df311f60adc00085bd007619840f880070c46089c13d8f9103d607641c78537008a0a1c38782e3056a2abc5af82b116e101167028df31a1e3d94038403b8a2613641ec80010b7a040447d84b10d1a1a2428984d91be608bc00083f1041609bc02482d1028500ce11780011512017c13f4027800209fc02a8286803b16f4004801d00ce00cc01d8057008a043407280f1004e01a407f8695014101a61858383000222340fd822700d1019e2de800900cd01b600083bf044e09aa033c01d006600ec02b8045021a039407880270b7a001c31182b50706030c44687c103f6089c1488139058202f2022ce650089015e00e802700ce00cc01d8057045204341c1869500021fb45d087e10e6e0c2c07280cd00ee01d4257815f1fe604fc209897915ba3a8c4bd828b04be07ac167827f00da287202bc30b01e2011402b810d0101015e086805680cf16f40048027003a00cc01d80670b7a125c0038623056a20245c54067808a04342de800900af0e0c0e18074808b039407883bf08da3e6427d403b804e00cc072808f04ca00740788e6f0136043411780cd0d2a015c033803b034a04fc076804504fe328c0f586071e650116085861508060112076cef10fb9019e019808f003a043403381330349015e08681d500ae019c21381af058e1162047c03301e20394737808f0c3e1562047c027003a00cc07880e51cde026c08685bd03be0024047409b8d620cac0e286ba811f1a54047897901fe3d1c4ad408f8266057a034c39b04fd01864c1898710ca24b44c2853b0b1d00ee13e8f990d5a000434a822f206e1e84083838f08da005c73781090bfa0a2c3f686070e7e00ec2d080f91ad20f642098ecb176a114a01dc8e919a224f2019c229003a00cc3bb8061007635c426b8917096601a423680170706026a01dc01d070600ec0308033003a01bc0868695011e03fc050c97512f21fb45d08ac112fd023e3bb801d0616009c6b983e704a6092c776406180661ddc00e80a107ce3e6405282168067007401d806f021a009c030808f0d2a1f8c3d585bd07b22dd466386a503d600cc1f88b9d070610ac03a403386160124019828904fe0e0c0ce4061803a00ec037810d004e0184047cd71070601d634a895b12fe218c4b2875d125501862de8b75198e0184654894c80c30f64185820500920a24303806080df0c2c03a403b803a000401d87771bd6019c037808e81bf07ec11382990135023e2de80070c460ad456c808f07b235c4061c56d0bd901be00e803b00de0282052c1fb09f502863bb84d70d2212cc236824f09f615fa037c01d007616f43bb8deb00ce188c003800107b20f9c7cc806f0ada03fc56b808f8d2a2f64822833d11f101be2578a0b0d0e07d2033c10708da0e0c12780f50f7100ee01d810d092e16f4003862300c20f646b8812680c31a541d5403b803a1a54117810d020e1f8c3d586dd03be019c01d806109ad00ee1178205009200ec166827e80cf1ac411781070b7a0f644ab81eb00ce01241f88e6f078a1812033c28504fe181c17a80f9131a273424089e080c312c40c2846d053100762de80090039017e30381eb1e6608ec474405781e20f7c26683bc80ab07ac02b401d82a6009c000869500ce043405080550ada007406680f100c21f8c3d5808f00be011c1ec80ed0c0e01bc078804707be0efc113800107b203b43038a34811f1a543f68ba10fc21cdc07f80c300ee0cfc12f867d128225ec3fe4061803a039407881530a9208b408140578c0e05da00ec0a102a6009c033810d00aa03fc2b680010d2a00743f687f317421e8c221805700be018404784d908a6140c186408f8d2a1f8c3d583d907ce1a945ce81eb044e38fc1bb8f9080c303fc34a87ed1742110c3f987a30fc6) (ReplayFast.packedGroup 6 0x1c07c800f01e600640128313003e071c3598325070217940908077161a01c459941218d2a03e435b8753000e0c4c19283591cf60e3c0478807115a237443f4077801e1a543f087a90fda1ef419284b7019a1acc5d485f10c7a384c39a8fb90fbe03b403b802f094241241708917029d03ce189801f038e16f431280f3161a01c640381ef00e100960038313003e16f40e386b301f2003c192869506920e041a381eb029603cc2ee801317b22d8435b84b50e5a05941398b0d159a2bac403840f024a01c40b5802481e70c4c00f862501e5006600385bd046e006208fc6b11caa047c1ac401981f20e2407c8387003103ce0e38121161a06cc4a4404d90620d94455401981f200641a285bd000e006402686d501f2003c1c080f306a606841d6808b0c5a342208fc6b102961b5464e8e6f034209bc1d640f381f20c941c085bd000e007c1898019009a1ac41ac8d21193a2ea4018827315422b345aa8b6515d60dac0b7885680c305544e6404d803207ac07c800f0d2a1fb44718ba10b3e272c4ef89b5044a0e044954019800e0c4c00f80f9001e0c9434a83811ac6033400c804d018a300c60b813501e6038c08e828f1cde063426187ed0fc22fc400b856107a603fc5fc87830c8211645b4811f04b203b420a8060826b358c192835301031ac4161404d8d6203e46b18381064a003c34a8359175208cc05d8d21009a03cc08e84c3024e15b407f8b5316c60dac574404d864a1ac464083590466198c29285171a86008a00cc0f91ac60e040038313003e003c2de8625020604d40628c17003203cc07b804c80330c4c2de801f18062dbc49286250d2a1fb40938ba1026e0e3c2de86251bae1bbc00c81e30c7a236c46b86db010101360e3804d161a294412d8806826b001c2de862501f2003c1c08d630626007c34a8b65024203cc3f68ba1024e04d45d48137969222944578225113904d65b28b5506d63484575412f856a2dc2093c93502c624c401989408243071c1da8b0c823f219c123892e80e71a5447187e10cfe167c3c1899f00e61312082c86b05c2267a081c60d0c4a2cca080c313003e036611b80d881f323ac1b08007112503d61c9853d0446052423240f18d2a238c2418ba681cb089444140df8d2a20e444188af113a1d74450405d855e24f443a89c30d2a07e447140258fa61c6c17d8e510cd60af4012805d0dd204d413440d98c5a2cca06bc6b120422ea475640c3903a206a05ec801076a1c1a05bcab30cfe057205ac69d0d3e226a052c325071202941a3814b015b3f246088087023102ae1c083fc814b078405286ef0585029605b83588143289c1308afa811f023c04dc7db0bce28ba047c2550486096c51e4085919a210c46d88b90eba232a040c6950f8a1ffc6df89e31f3a378a03bc47b135a26a40e789a480eb2f64471859f1cfd01c64678811035a210a037c32d014901a6667814c80cf0214211848909f90126196822703b6079426d404595c2079a01dc69f057d001e00080071c9900764ad8f4712f1001e1148045070601a401d801d0002001c08688eb12aa01242de80670c4e190a033c8bf12ea07cc2cf834a809323ac4bf895b12ea25642518066800f01a42de80070d2a01244be4069808a0e0c01d810d003a00042de806f00d20204321807511d61a543f187e10f561cdc3c189791b5a0cf403840758d2a23bc46389a50fc607cc6fa406f808a211c1c7810d003a1a544aa80750fda2e8403b897d12fe256c34f8ee31b0601ba03bc5bd0d2a1f843c187370c8601c406c891880e3131c78f84a31e9901be621896512f214e40ab4045808a01c4185806f0c0e19c2037c01d00760114037807112aa1a542de8975016208844a540718b7a00240378695125625fc4ba897d07263d8a037c04500de16f4004822f021a1ac434a892b12fe256c4be83930d3e2b7c3238070808b16f4004800111d60074022807712aa0434495897f12b625d44ac8321094637ea03bc00100ee23aa040c61f109101de470892b12fe22fc4bc839300ed01162de8009000201144754075800223aa022c5bd000201d4022406d87261924036407592fa24ac086897f045e1ac445f839300ee25e42d880750c0e17f203ac1f300e901de19088e680eb2e4c038c84d12f101b63e88ede80d31ac411782a880cf167c100405f89461b841c5887280b7128c19d85f680af1a7432480558fc60b5456f404992ea22fc169897e8077043400e86950b7a367c004896d12b625fc019c69f0a823bf478040278c920eda00ec01d0a2600cc15b8743004e19846ae800d044e04340cc830b03f6037c13f813b11f5009e00e8033056e1d0c28985bd021a00ec1c1830b01ae0154013822b0216015a013c30b004e0a44143804900ce016a02ac48d0ce9009e18585bd004e019c47d84b300a9009e30f830b04fe07ec102805b019a009a01dc01d00660adc28980010d2a00ec113805f00d21a2425984b1173a0efc02480ab05120bd4475894b10c6073445f4069803a00cc02f803b0b7a144c00084d1041601a4138867080d3042c1448ff51089017e01d822f00bd015e2bb8ab7011900ee2de810d0e86144c000803b00ce01a4268805704160a12034c513095e042c09782a680af16f402b805e80cf0adc000839a80bf0004303814480af144c35881fc807716f4000851311f6)) (q (ReplayFast.packedGroup 6 0x4c00686b101f20c9400785bd070209d401482c901ce037a014c3251ac604243318524802703e41c380f9064a003435885b106660e045d4863c801b03e41c4800701f2006402686b3064a16f40068013070e00a436a816700e71a34192811509e213d2030c80f1072228444188990356034c0c440298b7a001c07c800f00a60c9436f838100ee1acc6b182d70fb2078401b802f1476245c01488ab1132225c3e68dc280a71834030401381f20e1c00380f90032013403b850d1be600343598325001e0e041a28c491c2a01e413a81e306b203145ab8c17011e2834549812d101d003607c83250032013435980530b7a001c007838700260e042f180730052052c04d800d00da0d645ab815081373954654835903a2027a014c00700ee07bc07c8325001e16f46b181e100da02ec1ac802916ae026a029cdf301d212b41be862e8027001c07c8019009a16f42f180730d660c9403b801f062607bc08186d5013a03f4029868d002501ce003883901f20064026820907022284441800701f2203c0d58695016e07ac2c08188809b03e41c4804c80e30d94411404d800e16f402685e301f20e1c00380f9001e01dc1c0800503de02f2036c23905d20542002c8af115202d445588830c9a0012030c625003e0c4c097404d800e01cc07c8387000e01dc02680cd003203e4192800f0d2a16f41c0834500c201b403880a50d0e1c4c05d800b0052027c0be866d011d02ee07c80b181760b5a038c5bd0d2a001c07c800f00320134066807707020d14030806d189203a407b8ca90e2618a40be406d901e22bc41c889d110606ac3ae88a1043a3c9c44b406180ee16f4038801f0626040c0f788af115202d40368882809b03e4192800f000e0e041a3838703d601dc039804d017a018204fc09f0162021c17540bd9e6603b2030c8af115222ac441864d0191017644e86b51131013600380f9070e0c941a385bd03d6006405b804d014a1a1c029805d00c102c604f8f831fda165a04fc7e9032a068c2cb4061842a00c401c87790a323dd40bf40538c4a0c4c02e82150e260562026c0f9064a0d1c00385bd070e052c1c0800f009a018400681d700a618a40e58c5d16ae1fa2030c14b042a00e426b86290d1203547e4404d8c4a0c4c026805d801a013a026c215007200ac26b81cb0d1a1c4a00cc0f9070e006201ec3651041006601e810d01f200f41c4804d016202f40f58019070203e400780070d2a018404f8b610d6e049c3ff872d1fc2098c452805d115d00662de80070032013401e80b1017a1b5435880f90712181c00783250d2a0e0416480d7023e15b407f80df006200e4015826704c609443f6891714aa290c5278bf90306024c11a8f2f087d02f607c8389001e001c34a83811ac61964030809f019a04d435b812704c60974136405d81ca227201ec0f90712006402680bd03d6001c03b860701f21a54039805d070203f401e8aa30d6e1cb407581c7101e201c41c8899110622ac069828d1571017602e86b3000e01dc07c8325001e16f441382c907021a543f6873f0186039e1b2881e818722bc41c888311561edc450405d81f20e2400380f9001e0e0402e40bd800e01dc0268607003203e400783250d2a0e046b18389019a017435980bd175202c401e85e50d6e1cb406180e701d7098c1b2881b1fc220c2073c1c7100e220c455828d15f101de03b887e8187170412e880f114a22642858d54817b0e04192835916ae19c2058c007009a01ce2de85e280bb181c34a812101e6098c12e8077007a0d940618ba6809b0134086807303d603e4799805d0702018635880f9001e2d843ff82af00c1017607c8389000e01cc02e81eb001e0e0479980b7013e2d843ff806105f203c204fc843119e236c46588c71b1622e202ec1eb0712003c2de8381013e1ac416480ff1e66017204fcb6111c61ffc2cf89cb13be26d4112893a80e7013408680f9009a19646b180e3019a003c1c0811d064a001c09a809f03de2d840398f330ffe1ac414787bb00c205ec1e780ea813f233c46d88cb017a231a026c0f90712006409286b30cb603e40078325000e1a5405881eb01ce01341c080fd013e1fb447180130e7e1a0425a8365106a202c40d87b51051027e40788391132034c04f404d83d6209c799804c81db0d9441840e783d6001c05b88e30b3e0d9441740b7924e22a2058c019024a1acc32d80f9001e0c9400386950702358c06680b10bca078404f807703de238c799859d1c2603b406b80eb204217d45f88358813f1a544078807114a22bc41c887f1132220c1c988530a1602dc75a86eb0896118c04f83db05ee051c63b40b181f2358c066800f0702001c07380b100ee07bc471867f0b3e0412058c695114a22bc41c88991152220c09b80f50162228413b889681cf03e400783811ac604943598325000e1a5407484ad01ee3854317859d026e039c03b4137915e22a44418fa51155049607c8389024904d645288af113202f444e412581f2003c0038121024a2d843ff8365106a20ac4128225103504961c080f88243201c34a88a5115e0604780889c81e71a54012807706ca20d4415880b103606c41c982f91d6901de1b28810804b201c45288af016a060444e84a51105006607c8019021a0e240124071915a0d944194025800e16f411b80f9070e006407c8025068a) (ReplayFast.packedGroup 6 0xfac3764013800e00e41038e4d0f66004c00c88090c0e23ac4bc86990391006603785ab036a083c1f18b9d1f321a4c356897e802725f435c8007007200844ac8e4d040e1ecc404849700260ad44ff87c515be1f4c1d9866880273934003803900de16ac0da820f07c6085a005c5130e4e2e740984007800e3eca004c87f107222a445580090f9a2a9c3ab40099072016444b4007801600e40048013003200a400340198d5a14ac5168731011a211424a8de0800f00e4009800700121e6c475801b1d56255445f8027003225fc4ba8979076a374a013c01b0c423aac2d58d411af207ac66a828b129601f443140199d5622fc4a588631a9e3d02009c039100623ac4be80131c9a001c00480391d560064013838512ea1fb43de88bf0d5a24ac0d4897903ee020c0b690131fa1009e4ba8027070a0d8c485895b125625e435183211c01009e0de8363070a1ab40fb85ab12de018c2488e87181a3e6452c86930196038200cc013055a0e32009c007001200e44be897512b63aac74588bf002600644bf864915be0e4c013401992fe2554431894b0d6e192456f870b076a3d02009c8bf1d163aac00c897f12aa1924251803b12ca0e9c1c289790b4624ac05c8012804f0e1449540199d1625fc4aa88630c92128c37087fd151e140c14b40078072002400386212016056c19a87271c99001e475803910061a64004803900321ab47268513056e0aac00386c50a7225f44ba894b12b622fc43189650d6e016425385530e5a0ae45d7813d12f1006600480391c9a144c00382b712fe25d434c87ed17421adc3858863117e25f44a582fd1d52016415283b50221004e49581a912f100267d9896d001623ac0048003117e25c47268013006a25e400c869906423a3c6654013800625c44ad869912fe00cc0098d9e80130024005c10d1c9900264758009004e393401f897d117e256c34c800b00822552005c00b00330ab4495400b917e1a644be87e30f861fb44ad86a305fa0c840d489790016006440489651afa2a3c25386d28013002401340418946141435182fd0f8a016c2fb8ab30fa6036c06782e708fe12042ef8a8e804f00e44bf897d11d61a64013803f900625d2013c02712b500e60018970806b1ab43638fd10d8a354c1d2839d200e11e4294856e80531ac430d81b7005100ae2d18dda80531ac4068861b1e161ccc01c8212803312bc35685ab00921a8432887eb065e3e644e7807a802718840ad8702801b00d43c8400b87ca1ecc749820d0afe39941df4007834a13940ff902a800b0f841f48f988007000c08680f9070e0014001801901f2001c00580130b7a003400781eb068a00a47a883dd0c860d2c2d0897880530e04020848f0daa3ae422d803102160bac1494013801a16f40f5823705b500363588381055d002e07c8003071216f40038019000a0c9400786950702358c32c811d019a038c14787bb1cde005c26183cf07920f4c10f8ba90c82037c005901f0c860034594834d08f500362de825d03de29ba005c00f0702037c2de8695003e0c4c04281ef01b1001607c8387000a03e41a2800501f20e2400780070b7a002c0298151059616f400380f9001e0064001800502960e04005805300260034045808707121b540f5869502a230c47c888fb00523fcc21a877907b22392014c5bd00a607ac015848f1c31004e0eb806c801703e41c080050006006400780070b7a002c0098029010e0544618803f1fa500a60078381001607ac2de80150d1223ec014803100721de4015c5e300e900a62de804e802b0c947ff4013800e001400585bd03d618343128313016e072c015804e801707ac2de81d70e2601b42ce860d11c5001600180f9001e001c2de8381023a0e1c0058053001a020c00980050c5201440be4005800a21fa009c23100d900360a88f2f158d002e00180f91ac6038c1c3811d0cb20e041c48019001e001c2de800b0d1200340098015110a3fcc217842902f60fd414e8c81021604cc04685950b3618a42f18643016634dc00f8b66802b161c0148015053a011402686c302a22b3c219404d80ce224404b40458c1a189400f831316922bac41c80a7110500a64fd8f230546021c0458c810aee05442a5401381f2000c08e8d6301c61f9a006c0f9000604746b180e31952001c389400b9ac6038c08e8381064a003c00583590216352c3f3400b99521c4a001c0f9071203e41c38003001a1ac400c80f9064a001c34a85bd00160e0425b8077005207ac07e814b002609d40228061006200e41fd804c80c31ac403980ae808b203c41c88ab1132220c03081ab01a60a347e781931571004e00980f88053001c07c832500320034001800b00ee12dc1c086951ac600a403c802f006e026c030891701da07bc022807081370e0405583cc80f3003407c80190006002c08d8d62805303e400c800d0006004e2d880731f71002e192876c800703e41c480f9070e03e4009800d0d62006419280070b7a01dc014838100ba03b40f780710016052c36a8fc900063274018804d1442011422d8779176a3dba026c07101da245c022cf2b0079002e00380f90b7a0174038807703de03b435883250702358c06687d9009a002c017803700f2288434984a1008a1de4080407980e203b44858917008b011401e405d901e017441c404d81f202c46b14029800e))) (q (q (ReplayFast.packedGroup 5 0xd1c10182110dea085a00dc62b0626007c306812e80130054002832500720d1c1088203070e0024178801b003a00140008325068e07ac03b805d00e200f434b83650047202c010c2f9054900764258d5d1e7a022200dc387000218ac7ba8313003e18345b640098a320054002832500720d1c1088203070e00042bf8f710b9e17441f28f6d0dfe006c667832500020d1c1c080d5107a04ac0048e750b1a224c1b280a28013035441e801d1546024c33785910012172c076401da0a20b1431e401b82560c4c44983570395005601080050072003c00d801d064a0d1c1018387070200046cf810b1a420054344835706aa05340118aa30ada03fc5008b5b15e62dec1b58126804701fc0118141012900560028325068e00040838bb30422352408583870132003c1018381037e38a42e984590c5600941ac80151f4e33d41754025982630447d185e90045008600280390036145400ec325068e3dc437e401b800a00e400e8d430a2e0c941a383870002006c28b8d43038e0d540118c5d0596046425588628037000419283470256071c1c0800f066e02b400d868d0b9a333c087802500d2037407f856d04ce296a00dc001064a006c1a3401d864a00b41a3401b9f5202b200cc2831251004e4538365105900160028fb280230f841f48216800f16b40898016800b001c2388007000a06ec01c400592fa00140098011000e00e40108207003a006c4ba895b1d5625fc3f687bd0032140c4bc85550ece381a00cc6a300320f64013401d92b6393401c8007040e00840098011000a006c755897912ea25fc1b185a30d461ab4295890b0d8a2eac2ae831d0746019200dc95b1d5600742ed86070035007635c82bb12b23aac1ec8f6d003225e44ba85a312aa128c475801d1756137c19c8b38800b001c72680130072004401480050056256a002c1b50b56081c281897f0d5a00140fb855517d60c240258a5906a209fa015c007007206d41ec8011003100a60038039040e34fc30380111d56008400dc05712e900467268007002600e401082070a26006c0bc83eb07c6002c7cc8227200a0a54145802b002200a2015c6ad0d8a0d64160855d09de33f2014c9df11fe278c15a86990055004600380390042081c0098e4d0a2605e44ac80110d3223aa008c0070036008415d820707d6002c00886f700a9006e03785ab041e002a009c01312b50016356806f0b5606d4757800507c21a4c06380168027004c6cf800700720084103801b133e017c47c401b9b3e1a8c00d80278bb2167475588eb00b6255200dcd9f07b200666e68954802725f40038039004225d472680070072004c103902d0bb6) (ReplayFast.packedGroup 4 0xe240008fa9037e174c008883d00150046192834704220e242d483870d6217440088575008d004619283471f522eca001c005070e000c0028001002600644538313001218b400880e301de39bc358832504661f5c2fd4019800a003c002832500260e0400486b100320d6408583ad01161ac4000862d0c0617fa00cc005064a00041c38347070239545d4803106a600041c3838100062344189862d046e0062009c003000a00040094009800a0e24004401b807a225a008c565039500260048005068a004200ac899115e220c4548faf115500460048005007200441c080cd0002005400d80ef01c635242ec8a9b1e420f641e4903306be255200dc815167a176200ac0010cb2039c4494011800a00e41c08009019a003c000877d002203bc0718d490f32176431580150266024200ac3d91b3e35544cf89ad132e264c4338fab0d3a1b5a008c77d000220542ec83e90161002e449801f0039002600283250072003c00a8009003600441a38203042200041c38381107a002c0f58893003a07ac00fc8bf0d2e252c0108862803b26b443389811f56231c02182f9054a27b45ab89ea80230c941a3821104060e1c0088a3f0ef1006e00a8009007200141928347040608440058387001e0004315801d1fba006a00ec039000a0c9400480010c56)) (q (ReplayFast.packedGroup 3 0x3ec06a8239005e0ba40e986750fe228340058a93025a207a005c0770a3a162c459801b002a01c412d80a10d2e04a4011400782461acc19284ad1c2a03dc60780068013001400180390002048c359862b0f22044c3788161069d000e00486b10072001419280031e160344101871f1b35000e002800f00120014192800d0006366c00580198b520c9410183810151002e00280090d62000c005800d064a05ec3908345002700043c8400d800a0c94004800b0102000c11985a90d62366c05f876300220e24000800d01f500461c487de8017001400780090d62000c0028325068e16a434983810422080c5ce81eb070e) (q (ReplayFast.packedGroup 2 0x23ac0008f8c800701ac000c00100061acc0028325096e00e408b85a91b361e5425c82451ac6004c00780370022006400b40018006043400280010072000c060800f0702048c35983251892001c1ac81151862023c4494007800a000c01c80c107020024007811302460004624838700ee0e246eb800703c2) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29812 : (runProg 6 (evenMask 217) (s29812,get4 s29812 0) p29812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h61 h64 h75 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4505 u36 36) u60 60) u100 100) u124 124)
  have u67 := (R (R (R (R Z4506 u36 36) u60 60) u100 100) u124 124)
  have u5 := (R (R (R (R Z4507 u36 36) u60 60) u100 100) u124 124)
  have u69 := (R (R (R (R Z4508 u36 36) u60 60) u100 100) u124 124)
  have good : Claims4 f s29812 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z6689,Z897,Z897⟩,(R Z1791 u3 3),Z2663⟩,⟨⟨(R u71 Z320 71),(R (R Z5086 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1018 u92 92),Z6919,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2052 u36 36),(R u57 Z2946 57)⟩,⟨⟨Z491,Z5421,Z491,Z491⟩,⟨Z1205,Z7421,Z1205,Z1205⟩,Z2236,Z3447⟩,⟨⟨(R u94 Z692 94),(R (R Z5715 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7813,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2472,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4857 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u3 3),Z6737,(R Z941 u3 3),(R Z941 u3 3)⟩,Z1899,Z2705⟩,⟨⟨(R u71 Z361 71),(R (R Z5170 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,Z6990,Z1067,Z1067⟩,Z2083,(R u57 Z3031 57)⟩,⟨⟨Z546,(R (R Z5506 u60 60) u124 124),Z546,Z546⟩,⟨(R u57 Z1242 57),(R Z7485 u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3521⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5782,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,Z1595,(R u57 Z2512 57),Z3760⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4931,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z971,Z6814,Z971,Z971⟩,Z1928,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z5257 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1104 94),Z7088,(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2136,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z590,(R (R Z5586 u60 60) u124 124),Z590,Z590⟩,⟨(R u94 Z1319 94),Z7564,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2407,Z3591⟩,⟨⟨Z802,(R (R Z5830 u60 60) u124 124),Z802,Z802⟩,(R u1 Z1666 1),Z2576,Z3805⟩⟩,⟨⟨⟨Z286,(R (R Z4997 u36 36) u100 100),Z286,Z286⟩,⟨(R u28 Z987 28),(R Z6883 u119 119),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u7 Z1984 7),Z2888⟩,⟨⟨Z467,(R (R Z5352 u36 36) u100 100),Z467,Z467⟩,⟨(R u7 Z1146 7),Z7303,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2212 u11 11),Z3352⟩,⟨⟨(R Z647 u69 69),(R (R Z5683 u36 36) u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7701,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2438,Z3647⟩,⟨⟨(R u65 Z851 65),(R (R Z5869 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1744,Z2618,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4739 u36 36) u100 100),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z904,Z6715,Z904,Z904⟩,(R (R Z1813 u67 67) u100 100),Z2667⟩,⟨⟨(R u71 Z331 71),(R (R Z5131 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1022 u92 92),Z6933,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2058,(R u121 Z2956 121)⟩,⟨⟨(R u75 Z523 75),(R (R (R (R Z5452 u36 36) u60 60) u100 100) u124 124),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1220,Z7438,Z1220,Z1220⟩,Z2249,Z3456⟩,⟨⟨(R u7 Z713 7),(R (R Z5741 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7846,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2480 u46 46) u64 64),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4881 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z947,Z6780,Z947,Z947⟩,Z1905,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨(R u71 Z365 71),(R (R Z5185 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),(R Z7026 u119 119),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2097 57),(R u121 Z3055 121)⟩,⟨⟨(R u28 Z563 28),(R (R Z5527 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1271 121),Z7504,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2332,Z3527⟩,⟨⟨Z769,(R (R Z5786 u60 60) u124 124),Z769,Z769⟩,(R Z1601 u96 96),(R u121 Z2535 121),Z3778⟩⟩,⟨⟨⟨Z181,Z4946,Z181,Z181⟩,⟨(R u28 Z975 28),Z6818,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z1948 u46 46) u54 54),Z2830⟩,⟨⟨(R u65 Z430 65),Z5276,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1113 94),Z7105,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R Z2162 u46 46),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z609,(R (R Z5660 u36 36) u100 100),Z609,Z609⟩,⟨Z1341,Z7586,Z1341,Z1341⟩,Z2417,Z3609⟩,⟨⟨(R Z808 u96 96),(R (R Z5841 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,(R u65 Z1694 65),(R Z2586 u54 54),Z3822⟩⟩,⟨⟨⟨Z292,(R (R Z5027 u60 60) u124 124),Z292,Z292⟩,⟨Z993,Z6888,Z993,Z993⟩,(R u7 Z1993 7),(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z476,(R (R Z5359 u36 36) u100 100),Z476,Z476⟩,⟨(R u71 Z1161 71),Z7350,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2221,Z3375⟩,⟨⟨Z652,(R (R Z5689 u36 36) u100 100),Z652,Z652⟩,⟨Z1447,Z7720,Z1447,Z1447⟩,Z2444,Z3663⟩,⟨⟨Z859,Z6041,Z859,Z859⟩,Z1757,Z2632,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4782 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z6719,Z910,Z910⟩,(R Z1817 u67 67),(R (R Z2687 u36 36) u60 60)⟩,⟨⟨(R u7 Z335 7),(R (R Z5135 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1046 u5 5),Z6942,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2071,(R u121 Z2963 121)⟩,⟨⟨(R u75 Z532 75),Z5465,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R Z1229 u96 96),Z7456,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2275,Z3500⟩,⟨⟨(R u7 Z725 7),(R (R Z5752 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1554 32),(R Z7852 u119 119),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2498,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4899 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,Z6794,Z954,Z954⟩,Z1914,Z2735⟩,⟨⟨(R u71 Z369 71),(R (R Z5206 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,Z7055,Z1079,Z1079⟩,(R u121 Z2117 121),(R u121 Z3059 121)⟩,⟨⟨(R u75 Z574 75),(R (R Z5557 u60 60) u124 124),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u121 Z1279 121),Z7519,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2344 u110 110) u125 125),Z3546⟩,⟨⟨(R u32 Z774 32),(R (R Z5800 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,Z1605,(R u121 Z2544 121),Z3786⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4956,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u28 Z979 28),Z6837,(R u28 Z979 28),(R u28 Z979 28)⟩,Z1963,Z2846⟩,⟨⟨Z452,(R (R Z5301 u60 60) u124 124),Z452,Z452⟩,⟨Z1129,Z7158,Z1129,Z1129⟩,(R (R Z2183 u110 110) u122 122),Z3318⟩,⟨⟨(R Z625 u5 5),(R (R Z5667 u36 36) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u75 Z1381 75),Z7639,(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2427,Z3615⟩,⟨⟨(R u1 Z814 1),(R (R Z5852 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1701 65),Z2602,Z3826⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5045 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1002,Z6893,Z1002,Z1002⟩,(R u71 Z2007 71),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩,⟨⟨Z481,(R (R Z5388 u60 60) u124 124),Z481,Z481⟩,⟨(R u71 Z1172 71),Z7390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u75 Z2225 75),Z3385⟩,⟨⟨Z663,(R (R (R (R Z5696 u36 36) u60 60) u100 100) u124 124),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7732 u119 119),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2450,Z3671⟩,⟨⟨Z879,Z6257,Z879,Z879⟩,(R Z1761 u100 100),Z2643,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z4812,Z35,Z35⟩,⟨Z915,Z6729,Z915,Z915⟩,(R Z1894 u5 5),(R (R Z2692 u36 36) u60 60)⟩,⟨⟨(R u7 Z341 7),(R (R Z5155 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,Z6969,Z1054,Z1054⟩,(R Z2078 u100 100),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z5495,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R Z1233 u96 96),Z7475,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2292 u100 100) u124 124),Z3506⟩,⟨⟨(R u71 Z740 71),(R (R Z5777 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1566,(R Z2505 u128 128),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4919 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u67 67),Z6804,(R Z966 u67 67),(R Z966 u67 67)⟩,(R Z1922 u69 69),Z2764⟩,⟨⟨(R u1 Z392 1),(R (R Z5233 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7070,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u121 Z2125 121),Z3211⟩,⟨⟨(R u75 Z581 75),Z5576,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u28 Z1290 28),(R Z7551 u119 119),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2401,Z3570⟩,⟨⟨Z791,(R (R Z5814 u60 60) u124 124),Z791,Z791⟩,(R u32 (R u28 Z1623 28) 32),(R u121 Z2551 121),Z3799⟩⟩,⟨⟨⟨Z267,(R (R Z4991 u36 36) u100 100),Z267,Z267⟩,⟨Z983,Z6872,Z983,Z983⟩,(R (R Z1975 u110 110) u118 118),Z2851⟩,⟨⟨Z459,(R (R Z5310 u60 60) u124 124),Z459,Z459⟩,⟨(R u7 Z1139 7),(R Z7172 u119 119),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2188 u110 110) u122 122),Z3326⟩,⟨⟨Z638,(R (R Z5675 u36 36) u100 100),Z638,Z638⟩,⟨(R Z1389 u92 92),Z7658,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2432,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5862 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1712,(R (R Z2611 u118 118) u122 122),Z3830⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5056 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1009,Z6897,Z1009,Z1009⟩,(R u71 Z2018 71),(R u57 Z2937 57)⟩,⟨⟨Z487,(R (R Z5410 u60 60) u124 124),Z487,Z487⟩,⟨(R u32 Z1193 32),Z7399,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2232,Z3413⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5703 u36 36) u60 60) u100 100) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R Z7790 u119 119),(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2454,Z3690⟩,⟨⟨Z885,Z6513,Z885,Z885⟩,Z1765,Z2659,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,(R Z6697 u119 119),Z899,Z899⟩,Z1803,(R Z2664 u119 119)⟩,⟨⟨(R u71 Z321 71),(R (R Z5113 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1019,Z6923,Z1019,Z1019⟩,(R Z2053 u36 36),(R u57 Z2947 57)⟩,⟨⟨Z492,Z5427,Z492,Z492⟩,⟨Z1209,Z7423,Z1209,Z1209⟩,Z2242,Z3451⟩,⟨⟨(R Z700 u110 110),(R (R Z5723 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7817 u119 119),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2475 u46 46) u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4866 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z942 u3 3),Z6746,(R Z942 u3 3),(R Z942 u3 3)⟩,Z1900,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u71 Z362 71),Z5173,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),Z7005,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 Z2086 57),(R u57 Z3032 57)⟩,⟨⟨Z557,(R (R Z5508 u60 60) u124 124),Z557,Z557⟩,⟨(R u57 Z1248 57),Z7490,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2316 u46 46) u61 61),Z3522⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5783,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,Z1597,(R u57 Z2518 57),Z3762⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z4935 u60 60) u124 124),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u28 Z972 28),Z6815,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1931,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5266 u60 60) u124 124),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1105,Z7091,Z1105,Z1105⟩,(R Z2157 u46 46),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z598 u92 92),(R (R Z5655 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u94 Z1320 94),(R Z7566 u119 119),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2408,Z3594⟩,⟨⟨(R Z805 u96 96),(R (R Z5833 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,(R u1 Z1672 1),(R Z2581 u54 54),Z3806⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z5000 u36 36) u60 60) u100 100) u124 124),Z288,Z288⟩,⟨(R u28 Z988 28),Z6885,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u7 Z1986 7),Z2897⟩,⟨⟨Z469,(R (R Z5353 u36 36) u100 100),Z469,Z469⟩,⟨(R u7 Z1148 7),Z7305,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2217,Z3353⟩,⟨⟨(R Z649 u69 69),(R (R Z5684 u36 36) u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7702,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2439,Z3649⟩,⟨⟨(R u65 Z853 65),(R (R Z5871 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1746,Z2619,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4749 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z6716,Z905,Z905⟩,(R (R Z1814 u67 67) u100 100),Z2670⟩,⟨⟨(R u71 Z332 71),(R (R Z5132 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,Z6934,Z1023,Z1023⟩,Z2059,(R u121 Z2957 121)⟩,⟨⟨(R u75 Z525 75),(R (R Z5453 u36 36) u100 100),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1221,Z7440,Z1221,Z1221⟩,Z2255,Z3458⟩,⟨⟨(R u7 Z714 7),(R (R Z5745 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7848 u119 119),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2485,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4887 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z948,Z6782,Z948,Z948⟩,Z1908,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u71 Z366 71),(R (R Z5188 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),Z7031,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2099 57),(R u121 Z3056 121)⟩,⟨⟨Z564,(R (R (R (R Z5530 u36 36) u60 60) u100 100) u124 124),Z564,Z564⟩,⟨(R u121 Z1274 121),Z7508,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2334,Z3531⟩,⟨⟨(R u32 Z770 32),Z5787,(R u32 Z770 32),(R u32 Z770 32)⟩,(R Z1602 u96 96),(R u121 Z2538 121),Z3780⟩⟩,⟨⟨⟨Z184,Z4948,Z184,Z184⟩,⟨Z976,Z6827,Z976,Z976⟩,(R (R Z1949 u46 46) u54 54),Z2834⟩,⟨⟨(R u65 Z431 65),(R (R Z5283 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R Z7106 u119 119),Z1114,Z1114⟩,Z2164,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨Z615,(R (R (R (R Z5661 u36 36) u60 60) u100 100) u124 124),Z615,Z615⟩,⟨(R u28 Z1346 28),Z7621,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2423,Z3610⟩,⟨⟨(R Z809 u96 96),(R (R Z5845 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u65 Z1695 65),Z2589,Z3823⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5031,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z997,Z6889,Z997,Z997⟩,(R u7 Z1995 7),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z478,(R (R (R (R Z5361 u36 36) u60 60) u100 100) u124 124),Z478,Z478⟩,⟨(R u71 Z1163 71),Z7351,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u75 Z2222 75),Z3378⟩,⟨⟨Z653,(R (R Z5690 u36 36) u100 100),Z653,Z653⟩,⟨Z1461,Z7727,Z1461,Z1461⟩,Z2446,Z3665⟩,⟨⟨Z864,Z6057,Z864,Z864⟩,Z1758,Z2635,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4797 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z6720,Z911,Z911⟩,Z1871,(R Z2689 u36 36)⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5136 u36 36) u60 60) u100 100) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1049 u5 5),Z6955,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2072,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u75 Z535 75),(R (R Z5471 u60 60) u124 124),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R Z1230 u96 96),Z7457,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2281,Z3501⟩,⟨⟨(R u71 Z733 71),(R (R Z5759 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u32 Z1557 32),(R (R Z2501 u110 110) u128 128),Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4901 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z6795,Z958,Z958⟩,(R Z1919 u69 69),(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u71 Z370 71),Z5218,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1082,Z7059,Z1082,Z1082⟩,(R u121 Z2119 121),(R u121 Z3060 121)⟩,⟨⟨(R u75 Z576 75),(R (R Z5564 u60 60) u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u121 Z1280 121),Z7520,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2345 u110 110) u125 125),Z3547⟩,⟨⟨(R u32 Z777 32),(R (R Z5805 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u32 (R u28 Z1611 28) 32),(R u121 Z2547 121),Z3787⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4962,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z980,Z6852,Z980,Z980⟩,(R (R Z1971 u110 110) u118 118),Z2848⟩,⟨⟨Z453,Z5304,Z453,Z453⟩,⟨(R u7 Z1132 7),Z7167,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2185 u110 110) u122 122),Z3321⟩,⟨⟨Z629,(R (R Z5669 u36 36) u100 100),Z629,Z629⟩,⟨(R u75 Z1384 75),Z7640,(R u75 Z1384 75),(R u75 Z1384 75)⟩,Z2428,Z3619⟩,⟨⟨(R u1 Z817 1),(R (R Z5855 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1703 65),(R (R Z2607 u118 118) u122 122),Z3827⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5049 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1003,Z6894,Z1003,Z1003⟩,(R u71 Z2010 71),(R (R Z2927 u118 118) u119 119)⟩,⟨⟨Z482,(R (R Z5395 u60 60) u124 124),Z482,Z482⟩,⟨(R Z1177 u119 119),Z7392,(R Z1177 u119 119),(R Z1177 u119 119)⟩,Z2226,Z3386⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5698 u36 36) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7783,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2451,Z3675⟩,⟨⟨Z882,Z6333,Z882,Z882⟩,(R Z1762 u100 100),Z2647,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4824 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z6732,Z917,Z917⟩,(R Z1895 u5 5),Z2693⟩,⟨⟨(R u7 Z342 7),Z5160,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1056,Z6978,Z1056,Z1056⟩,(R Z2079 u100 100),Z3018⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5497 u60 60) u124 124),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R Z1234 u96 96),Z7479,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2293 u100 100) u124 124),Z3509⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5779,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,Z1579,(R (R Z2506 u110 110) u128 128),Z3756⟩⟩,⟨⟨⟨Z87,Z4921,Z87,Z87⟩,⟨(R Z968 u67 67),Z6806,(R Z968 u67 67),(R Z968 u67 67)⟩,(R Z1923 u69 69),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5248 u36 36) u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7071,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2126 121),Z3231⟩,⟨⟨Z583,(R (R Z5579 u60 60) u124 124),Z583,Z583⟩,⟨(R u28 Z1291 28),Z7558,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2402,Z3585⟩,⟨⟨Z795,(R (R Z5816 u60 60) u124 124),Z795,Z795⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2556,Z3800⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4992 u36 36) u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u28 Z984 28),Z6878,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z1976 u110 110) u118 118),Z2878⟩,⟨⟨Z460,(R (R Z5312 u60 60) u124 124),Z460,Z460⟩,⟨(R u7 Z1141 7),Z7294,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2189,Z3328⟩,⟨⟨Z641,(R (R (R (R Z5678 u36 36) u60 60) u100 100) u124 124),Z641,Z641⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7682,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2433,Z3642⟩,⟨⟨(R u65 Z845 65),(R (R Z5864 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1729,(R (R Z2612 u118 118) u122 122),Z3833⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5061 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1012,Z6898,Z1012,Z1012⟩,(R u71 Z2021 71),(R u57 Z2939 57)⟩,⟨⟨Z488,(R (R Z5413 u60 60) u124 124),Z488,Z488⟩,⟨Z1195,Z7400,Z1195,Z1195⟩,(R u75 Z2233 75),Z3418⟩,⟨⟨Z679,(R (R Z5704 u36 36) u100 100),Z679,Z679⟩,⟨Z1485,Z7791,Z1485,Z1485⟩,Z2459,Z3691⟩,⟨⟨Z891,Z6585,Z891,Z891⟩,(R (R Z1787 u3 3) u36 36),(R Z2660 u119 119),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,(R Z6709 u119 119),Z902,Z902⟩,Z1805,(R Z2665 u119 119)⟩,⟨⟨(R u71 Z322 71),(R (R Z5127 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1020 u92 92),Z6928,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2054,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u75 Z520 75),(R (R Z5429 u60 60) u124 124),(R u75 Z520 75),(R u75 Z520 75)⟩,⟨Z1212,Z7430,Z1212,Z1212⟩,Z2243,Z3454⟩,⟨⟨Z705,(R (R Z5730 u60 60) u124 124),Z705,Z705⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7837,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2477 u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4874 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u3 3),Z6764,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1902,(R Z2714 u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z5176 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u69 69),Z7007,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2089 57),(R u57 Z3033 57)⟩,⟨⟨(R u28 Z558 28),(R (R Z5521 u36 36) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1265 121),Z7497,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2318 u46 46) u61 61),Z3524⟩,⟨⟨(R u71 Z751 71),(R (R Z5784 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1598,(R u57 Z2521 57),Z3763⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z4941,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨Z973,Z6816,Z973,Z973⟩,Z1937,Z2826⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5272,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u94 Z1107 94),Z7092,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R Z2159 u46 46),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨Z599,(R (R Z5657 u36 36) u100 100),Z599,Z599⟩,⟨(R u94 Z1331 94),Z7576,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2411,Z3595⟩,⟨⟨Z806,(R (R Z5835 u60 60) u124 124),Z806,Z806⟩,(R u65 Z1689 65),(R Z2582 u54 54),Z3818⟩⟩,⟨⟨⟨Z289,(R (R Z5010 u60 60) u124 124),Z289,Z289⟩,⟨Z989,Z6886,Z989,Z989⟩,(R u7 Z1987 7),(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z470,(R (R Z5357 u36 36) u100 100),Z470,Z470⟩,⟨(R u7 Z1149 7),Z7316,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u75 Z2219 75),Z3357⟩,⟨⟨(R Z650 u69 69),(R (R (R (R Z5685 u36 36) u60 60) u100 100) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7703,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2441,Z3651⟩,⟨⟨(R u65 Z854 65),(R (R Z5872 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1755,Z2620,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z6717,Z906,Z906⟩,(R (R Z1815 u67 67) u100 100),Z2673⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5133 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1032,Z6935,Z1032,Z1032⟩,Z2064,(R u121 Z2961 121)⟩,⟨⟨(R u75 Z529 75),Z5460,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1224,Z7442,Z1224,Z1224⟩,Z2269,Z3491⟩,⟨⟨(R u7 Z719 7),(R (R Z5748 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z7850 u119 119),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2487,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4892 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z950,Z6791,Z950,Z950⟩,Z1909,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5190 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R Z7033 u119 119),Z1076,Z1076⟩,(R u121 Z2112 121),(R u121 Z3057 121)⟩,⟨⟨(R u28 Z566 28),(R (R Z5540 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1276 121),Z7510,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,Z3534⟩,⟨⟨Z771,(R (R Z5788 u60 60) u124 124),Z771,Z771⟩,(R Z1603 u96 96),(R u121 Z2541 121),Z3782⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4950 u60 60) u124 124),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z977,Z6835,Z977,Z977⟩,Z1951,Z2836⟩,⟨⟨Z440,(R (R Z5290 u60 60) u124 124),Z440,Z440⟩,⟨(R u94 Z1116 94),Z7126,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2171,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R Z620 u5 5),(R (R Z5664 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1378,Z7628,Z1378,Z1378⟩,Z2425,Z3611⟩,⟨⟨(R Z810 u96 96),(R (R Z5848 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u65 Z1698 65),Z2590,Z3824⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5034 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z999,Z6890,Z999,Z999⟩,(R u7 Z1996 7),Z2923⟩,⟨⟨Z479,(R (R Z5371 u60 60) u124 124),Z479,Z479⟩,⟨(R u71 Z1167 71),Z7375,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2223,Z3382⟩,⟨⟨Z654,(R (R (R (R Z5691 u36 36) u60 60) u100 100) u124 124),Z654,Z654⟩,⟨Z1464,Z7728,Z1464,Z1464⟩,Z2448,Z3666⟩,⟨⟨Z873,Z6065,Z873,Z873⟩,(R Z1759 u100 100),Z2639,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z6725,Z913,Z913⟩,Z1879,(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R u7 Z339 7),Z5142,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1050,Z6957,Z1050,Z1050⟩,Z2076,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u75 Z538 75),(R (R Z5486 u60 60) u124 124),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨Z1231,Z7458,Z1231,Z1231⟩,(R (R Z2289 u100 100) u124 124),Z3503⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R Z5766 u60 60) u124 124),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,(R u32 Z1560 32),(R (R Z2503 u110 110) u128 128),Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4903 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z6802,Z961,Z961⟩,(R Z1920 u69 69),(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z386,(R (R Z5220 u60 60) u124 124),Z386,Z386⟩,⟨Z1088,Z7064,Z1088,Z1088⟩,(R u121 Z2121 121),(R Z3069 u124 124)⟩,⟨⟨(R u75 Z577 75),(R (R Z5570 u60 60) u124 124),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1282,Z7535,Z1282,Z1282⟩,(R (R Z2346 u110 110) u125 125),Z3550⟩,⟨⟨Z785,(R (R Z5809 u60 60) u124 124),Z785,Z785⟩,(R u32 (R u28 Z1612 28) 32),(R u121 Z2548 121),Z3793⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R (R Z4964 u60 60) u124 124),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u28 Z981 28),Z6860,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z1973 u118 118),Z2849⟩,⟨⟨Z456,(R (R Z5305 u60 60) u124 124),Z456,Z456⟩,⟨(R u7 Z1135 7),Z7168,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2186 u122 122),Z3322⟩,⟨⟨Z632,(R (R (R (R Z5670 u36 36) u60 60) u100 100) u124 124),Z632,Z632⟩,⟨(R u75 Z1386 75),Z7641,(R u75 Z1386 75),(R u75 Z1386 75)⟩,Z2429,Z3620⟩,⟨⟨(R u1 Z823 1),(R (R Z5858 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1704 65),(R (R Z2608 u118 118) u122 122),Z3828⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5052 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1006,Z6895,Z1006,Z1006⟩,(R u71 Z2012 71),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨Z484,(R (R Z5401 u60 60) u124 124),Z484,Z484⟩,⟨Z1182,Z7393,Z1182,Z1182⟩,(R u75 Z2228 75),Z3388⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R (R Z5700 u36 36) u60 60) u100 100) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7787,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2452,Z3677⟩,⟨⟨Z883,Z6477,Z883,Z883⟩,Z1763,Z2649,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u3 3),Z6733,(R Z938 u3 3),(R Z938 u3 3)⟩,(R Z1897 u5 5),Z2696⟩,⟨⟨(R u7 Z343 7),(R (R Z5163 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,Z6980,Z1062,Z1062⟩,(R Z2081 u100 100),(R u57 Z3029 57)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z5501 u60 60) u124 124),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨Z1235,Z7483,Z1235,Z1235⟩,(R (R Z2294 u100 100) u124 124),Z3517⟩,⟨⟨(R u71 Z745 71),Z5780,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1592,Z2507,Z3757⟩⟩,⟨⟨⟨Z141,Z4926,Z141,Z141⟩,⟨(R Z969 u67 67),Z6807,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1924,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨(R u65 Z418 65),(R (R Z5253 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7073,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2128 121),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z585,(R (R Z5582 u60 60) u124 124),Z585,Z585⟩,⟨(R u28 Z1302 28),Z7561,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2404,Z3586⟩,⟨⟨Z797,(R (R Z5821 u60 60) u124 124),Z797,Z797⟩,Z1659,Z2560,Z3801⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4995 u36 36) u100 100),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u28 Z985 28),Z6879,(R u28 Z985 28),(R u28 Z985 28)⟩,Z1977,Z2884⟩,⟨⟨Z461,(R (R Z5325 u60 60) u124 124),Z461,Z461⟩,⟨(R u7 Z1143 7),Z7296,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2191,Z3335⟩,⟨⟨Z644,(R (R Z5681 u36 36) u100 100),Z644,Z644⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7684 u119 119),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2435,Z3644⟩,⟨⟨(R u65 Z847 65),(R (R Z5866 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1735 u36 36),Z2613,Z3837⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5066,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1015,Z6899,Z1015,Z1015⟩,Z2030,(R u57 Z2941 57)⟩,⟨⟨Z489,(R (R Z5415 u60 60) u124 124),Z489,Z489⟩,⟨(R u32 Z1197 32),Z7407,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u75 Z2234 75),Z3443⟩,⟨⟨(R u94 Z681 94),(R (R (R (R Z5705 u36 36) u60 60) u100 100) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1487,Z7794,Z1487,Z1487⟩,Z2461,Z3694⟩,⟨⟨Z892,(R Z6597 u119 119),Z892,Z892⟩,(R (R Z1788 u3 3) u36 36),(R Z2661 u119 119),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4733,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z6713,Z903,Z903⟩,Z1808,Z2666⟩,⟨⟨(R u71 Z330 71),(R (R Z5128 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1021 u92 92),Z6930,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2055 u36 36),(R u121 Z2955 121)⟩,⟨⟨(R u75 Z522 75),(R (R Z5449 u36 36) u100 100),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1215,Z7432,Z1215,Z1215⟩,Z2246,Z3455⟩,⟨⟨(R u7 Z707 7),(R (R Z5736 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7839 u119 119),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2478 u46 46) u64 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,Z6779,Z945,Z945⟩,Z1903,(R Z2715 u100 100)⟩,⟨⟨(R u71 Z364 71),(R (R Z5181 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1073 u69 69),Z7016,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2095 57),(R u57 Z3034 57)⟩,⟨⟨(R u28 Z560 28),(R (R Z5522 u36 36) u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1270 121),Z7499,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2320 u46 46) u61 61),Z3525⟩,⟨⟨Z758,Z5785,Z758,Z758⟩,(R Z1600 u96 96),(R u57 Z2522 57),Z3775⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4945,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z974,(R Z6817 u119 119),Z974,Z974⟩,(R (R Z1945 u46 46) u54 54),Z2827⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5275 u60 60) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u94 Z1110 94),Z7096,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R Z2161 u46 46),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨Z602,(R (R Z5658 u36 36) u100 100),Z602,Z602⟩,⟨(R (R Z1338 u92 92) u122 122),Z7584,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2413,Z3596⟩,⟨⟨(R Z807 u96 96),(R (R Z5837 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,(R u65 Z1692 65),(R Z2585 u54 54),Z3821⟩⟩,⟨⟨⟨Z291,(R (R Z5019 u60 60) u124 124),Z291,Z291⟩,⟨(R u28 Z990 28),Z6887,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u7 Z1990 7),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z473,(R (R Z5358 u36 36) u100 100),Z473,Z473⟩,⟨(R u71 Z1158 71),Z7332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2220,Z3359⟩,⟨⟨(R Z651 u69 69),(R (R Z5688 u36 36) u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u28 Z1418 28) u60 60),Z7710,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2443,Z3661⟩,⟨⟨(R u65 Z856 65),Z6029,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1756,Z2630,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4766 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z6718,Z909,Z909⟩,(R (R Z1816 u67 67) u100 100),Z2679⟩,⟨⟨Z334,(R (R Z5134 u36 36) u100 100),Z334,Z334⟩,⟨(R Z1044 u5 5),Z6937,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2070,(R u121 Z2962 121)⟩,⟨⟨(R u75 Z531 75),(R (R Z5462 u60 60) u124 124),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1227,(R Z7443 u119 119),Z1227,Z1227⟩,Z2272,Z3498⟩,⟨⟨(R u7 Z720 7),(R (R Z5750 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R Z7851 u119 119),Z1553,Z1553⟩,Z2489,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4896 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,Z6793,Z952,Z952⟩,Z1911,Z2719⟩,⟨⟨(R u71 Z368 71),(R (R Z5192 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,(R Z7036 u119 119),Z1077,Z1077⟩,(R u121 Z2115 121),(R u121 Z3058 121)⟩,⟨⟨(R u75 Z573 75),(R (R Z5549 u60 60) u124 124),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u121 Z1277 121),Z7518,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2342 u110 110) u125 125),Z3545⟩,⟨⟨Z773,(R (R Z5794 u60 60) u124 124),Z773,Z773⟩,(R Z1604 u96 96),(R u121 Z2542 121),Z3783⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4955,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u28 Z978 28),Z6836,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1957,Z2839⟩,⟨⟨Z450,(R (R Z5296 u60 60) u124 124),Z450,Z450⟩,⟨(R Z1125 u118 118),Z7141,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2177,Z3317⟩,⟨⟨(R Z621 u5 5),(R (R Z5666 u36 36) u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u75 Z1379 75),(R Z7632 u119 119),(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2426,Z3613⟩,⟨⟨Z811,(R (R Z5850 u60 60) u124 124),Z811,Z811⟩,(R u65 Z1700 65),Z2596,Z3825⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5040 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1000,Z6892,Z1000,Z1000⟩,(R u7 Z1997 7),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩,⟨⟨Z480,(R (R Z5380 u60 60) u124 124),Z480,Z480⟩,⟨(R u71 Z1169 71),Z7386,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u75 Z2224 75),Z3384⟩,⟨⟨Z657,(R (R Z5694 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z7730,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2449,Z3670⟩,⟨⟨Z877,Z6233,Z877,Z877⟩,(R Z1760 u100 100),Z2642,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4811 u60 60) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z914,Z6726,Z914,Z914⟩,(R Z1893 u5 5),(R (R Z2691 u36 36) u60 60)⟩,⟨⟨(R u7 Z340 7),(R (R Z5146 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1053,Z6960,Z1053,Z1053⟩,(R Z2077 u100 100),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5492 u60 60) u124 124),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R Z1232 u96 96),Z7464,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2291 u124 124),Z3505⟩,⟨⟨(R u71 Z739 71),(R (R Z5772 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u32 Z1563 32),(R (R Z2504 u110 110) u128 128),Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u67 67),Z6803,(R Z964 u67 67),(R Z964 u67 67)⟩,(R Z1921 u69 69),(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z387,Z5225,Z387,Z387⟩,⟨(R (R Z1098 u30 30) u54 54),Z7069,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2123 121),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u75 Z579 75),(R (R Z5575 u60 60) u124 124),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1288,Z7549,Z1288,Z1288⟩,(R Z2347 u125 125),Z3566⟩,⟨⟨Z788,(R (R Z5812 u60 60) u124 124),Z788,Z788⟩,(R u32 Z1614 32),(R u121 Z2550 121),Z3795⟩⟩,⟨⟨⟨Z247,(R (R Z4977 u60 60) u124 124),Z247,Z247⟩,⟨Z982,Z6869,Z982,Z982⟩,(R (R Z1974 u110 110) u118 118),Z2850⟩,⟨⟨Z457,(R (R Z5308 u60 60) u124 124),Z457,Z457⟩,⟨(R u7 Z1137 7),Z7170,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2187 u110 110) u122 122),Z3325⟩,⟨⟨Z635,(R (R Z5673 u36 36) u100 100),Z635,Z635⟩,⟨(R u75 Z1387 75),Z7656,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2430,Z3632⟩,⟨⟨(R u65 Z840 65),(R (R Z5860 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1706,(R Z2610 u122 122),Z3829⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5054 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1008,Z6896,Z1008,Z1008⟩,(R u71 Z2016 71),(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z486,(R (R Z5406 u60 60) u124 124),Z486,Z486⟩,⟨(R u32 Z1184 32),(R Z7397 u119 119),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u75 Z2230 75),Z3390⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5701 u36 36) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z7788,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2453,Z3689⟩,⟨⟨Z884,(R Z6489 u119 119),Z884,Z884⟩,(R Z1764 u100 100),Z2655,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4847 u36 36) u60 60) u100 100) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u3 3),Z6735,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1898,Z2699⟩,⟨⟨(R u7 Z344 7),Z5167,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1064,Z6988,Z1064,Z1064⟩,(R Z2082 u100 100),(R u57 Z3030 57)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5504 u60 60) u124 124),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u57 Z1239 57),Z7484,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,Z3519⟩,⟨⟨(R u71 Z746 71),(R (R Z5781 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1594,(R u57 Z2509 57),Z3759⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4927,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z970,Z6812,Z970,Z970⟩,Z1925,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5256 u36 36) u60 60) u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1103,Z7078,Z1103,Z1103⟩,Z2131,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z587,(R (R Z5584 u60 60) u124 124),Z587,Z587⟩,⟨(R Z1313 u30 30),(R Z7563 u119 119),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2405,Z3589⟩,⟨⟨Z799,(R (R Z5826 u60 60) u124 124),Z799,Z799⟩,(R u1 Z1663 1),Z2570,Z3803⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4996 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z986,(R Z6880 u119 119),Z986,Z986⟩,(R u7 Z1981 7),Z2885⟩,⟨⟨Z466,(R (R Z5338 u60 60) u124 124),Z466,Z466⟩,⟨(R u7 Z1145 7),Z7298,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,Z3351⟩,⟨⟨(R Z646 u69 69),(R (R Z5682 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z7687 u119 119),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2437,Z3645⟩,⟨⟨(R u65 Z849 65),(R (R Z5868 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1743,Z2614,Z3839⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5071 u60 60) u124 124),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1017 u92 92),(R Z6900 u119 119),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2044,(R u57 Z2945 57)⟩,⟨⟨Z490,(R (R Z5417 u60 60) u124 124),Z490,Z490⟩,⟨(R u32 Z1200 32),Z7412,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u75 Z2235 75),Z3446⟩,⟨⟨Z689,(R (R (R (R Z5707 u36 36) u60 60) u100 100) u124 124),Z689,Z689⟩,⟨(R Z1499 u125 125),(R Z7796 u119 119),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2463,Z3696⟩,⟨⟨Z894,(R Z6685 u119 119),Z894,Z894⟩,(R (R Z1790 u3 3) u36 36),(R Z2662 u119 119),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29812 ok29812)
