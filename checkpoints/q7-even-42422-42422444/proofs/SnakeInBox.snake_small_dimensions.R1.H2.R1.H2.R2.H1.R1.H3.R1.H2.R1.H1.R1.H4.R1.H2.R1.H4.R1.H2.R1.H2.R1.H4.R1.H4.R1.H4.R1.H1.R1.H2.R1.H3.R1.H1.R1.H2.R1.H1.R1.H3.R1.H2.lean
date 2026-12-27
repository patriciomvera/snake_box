import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s41781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 15369314467) (lf 7527028272577902870556) (lf 15369314467) (lf 15369314467)) (node (lf 129206509478091) (lf 112162668904506) (lf 129206509478091) (lf 129206509478091)) (node (lf 108203214782563847118798886) (lf 972854492306014220) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 9150611967044938924060) (lf 129205167022243) (lf 129205167022243)) (node (lf 123709085556881) (lf 139653412798566) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574827) (lf 7305703374689027883040) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1220629) (lf 954862086109429812) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 7822239236948668891180) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769431) (lf 9371954913417183887446) (lf 66526963769431) (lf 66526963769431)) (lf 679987)) (node (node (lf 18143888236557) (lf 963869282075574296) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 128654940913716) (lf 5033746499) (lf 5033746499)) (node (lf 14967038159) (lf 7231754255613330292744) (lf 14967038159) (lf 14967038159)) (lf 17114718431))) (node (node (node (lf 1597575) (lf 3473723) (lf 1597575) (lf 1597575)) (node (lf 1026915284316078212) (lf 8412526031313100505116) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 51132458639373) (lf 9150548933142830039098) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642341) (lf 972858890352525332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 8486313014205142695976) (lf 12684992683) (lf 12684992683)) (node (lf 1728707) (lf 8486511192379956658252) (lf 1728707) (lf 1728707)) (node (lf 132507192058031) (lf 8781587015776552484896) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 17046757502) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 131952938975276) (lf 8120606761) (lf 8120606761)) (node (lf 16711885013) (lf 9371972933313251541088) (lf 16711885013) (lf 16711885013)) (lf 8121147495)) (node (node (lf 103914386137229) (lf 1116994970222805016) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289283) (lf 8855392017465150701620) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517664) (lf 720650714149552136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3383707))) (node (node (node (lf 1155205) (lf 3440973) (lf 1155205) (lf 1155205)) (node (lf 127005875298467) (lf 117658213859356) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 131955086458956) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 792716004769005590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 3506553) (lf 1140957193) (lf 1140957193)) (node (lf 1450159) (lf 126455112319016) (lf 1450159) (lf 1450159)) (node (lf 9003002018649834406084) (lf 9372062994310682837068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1974385) (lf 7674755358550294872112) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 1080990363466727526) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103366643761306) (lf 9150539918246993887276) (lf 103366643761306) (lf 103366643761306)) (node (lf 1810525) (lf 9371999957110039068772) (lf 1810525) (lf 1810525)) (lf 140754200461528)) (node (node (lf 10805829783) (lf 1117004865827602456) (lf 10805829783) (lf 10805829783)) (node (lf 12027736550504384708614) (lf 9150639001836842729524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746396616225063072) (lf 6493920523659648335884) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3293455))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 8265096193911231774748) (lf 7046766601) (lf 7046766601)) (node (lf 16040845519) (lf 136353804124246) (lf 16040845519) (lf 16040845519)) (node (lf 7315693645) (lf 7231844337501482516506) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849705) (lf 8855464068462118993960) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881943) (lf 9150611997831264501844) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837104) (lf 8781587036667273412678) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48930482233353) (lf 819747494782369816) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550856879) (lf 9371999926323713490988) (lf 12550856879) (lf 12550856879)) (node (lf 14832738461) (lf 720652914045222924) (lf 14832738461) (lf 14832738461)) (lf 2007277)) (node (node (lf 123705863938193) (lf 1026943867054456856) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253833) (lf 8265060179407863906358) (lf 14564253833) (lf 14564253833)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3326257) (lf 155659) (lf 155659)) (node (lf 12148121769) (lf 9150341751067296202780) (lf 12148121769) (lf 12148121769)) (node (lf 13893198019) (lf 125356808634426) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 6125012668180596998164) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204834) (lf 9150638988642703196188) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16174948497) (lf 136355548954736) (lf 16174948497) (lf 16174948497)) (node (lf 69826438324327) (lf 792721502327144480) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801187861) (lf 1144013270459334708) (lf 46732801187861) (lf 46732801187861)) (node (lf 134153036538004) (lf 9371765739143089799212) (lf 134153036538004) (lf 134153036538004)) (node (lf 53332287332377) (lf 9150611998930776129622) (lf 53332287332377) (lf 53332287332377)) (lf 1859795)) (node (node (lf 33537319477269) (lf 12214255640) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235326147) (lf 7822338320538517733428) (lf 15235326147) (lf 15235326147)) (node (lf 17114587295) (lf 5534689829625983565832) (lf 17114587295) (lf 17114587295)) (lf 17249067233))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9371972912422530613306) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196226605860044900) (lf 693636812966674454) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 11879686285) (lf 7527091329569755938856) (lf 11879686285) (lf 11879686285)) (node (lf 51133264076869) (lf 9371954907919625748556) (lf 51133264076869) (lf 51133264076869)) (node (lf 131407411994831) (lf 792724800862027814) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47830836387863) (lf 963886877550231636) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405189058061565992) (lf 8265060173910305767468) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14967087259) (lf 9371981940512506298464) (lf 14967087259) (lf 14967087259)) (lf 8523800663)) (node (node (lf 8117414157133615939732) (lf 14362001432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369609413) (lf 9150548929844295155764) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 7969786148149640167432) (lf 123710025179345) (lf 123710025179345)) (lf 3260681))) (node (node (node (lf 1613957) (lf 3211601) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 128653330300956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989319) (lf 123159530176596) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690218) (lf 882787997316579350) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 8855401042256591503444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856716849) (lf 1071953475720249392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 774704900767711256) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 8855401020266358947884) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 8855491124144743727206) (lf 6241820749) (lf 6241820749)) (lf 1007725)) (node (node (lf 1302683) (lf 1026937269984591896) (lf 1302683) (lf 1302683)) (node (lf 14430036163) (lf 8855274924974350483510) (lf 14430036163) (lf 14430036163)) (node (lf 7181492323) (lf 7674512144379207122956) (lf 7181492323) (lf 7181492323)) (lf 3162391))) (node (node (node (lf 11342520453) (lf 3318163) (lf 11342520453) (lf 11342520453)) (node (lf 11879653513) (lf 8855392004271011168284) (lf 11879653513) (lf 11879653513)) (node (lf 12396716465226540220432) (lf 128657893703776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726117) (lf 7969714100451206758426) (lf 15906726117) (lf 15906726117))) (node (node (lf 7674638256168252833928) (lf 196615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030800529) (lf 9150638995239772962856) (lf 132503030800529) (lf 132503030800529)) (node (lf 118211661586583) (lf 9150621005030519259220) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011597390000) (lf 972888577166475338) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10404098780955983101962) (lf 1008898681950502936) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17114292383) (lf 100067638165556) (lf 17114292383) (lf 17114292383)) (node (lf 69825364418591) (lf 76974069186572) (lf 69825364418591) (lf 69825364418591)) (lf 1941693)) (node (node (lf 123156108132496) (lf 1144037459110920216) (lf 123156108132496) (lf 123156108132496)) (node (lf 14564335753) (lf 8265096208204882935862) (lf 14564335753) (lf 14564335753)) (node (lf 13134604257418583777348) (lf 720652913172807692) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3326241)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 15369412777) (lf 8412490002516081475612) (lf 15369412777) (lf 15369412777)) (node (lf 1679437) (lf 136351925076026) (lf 1679437) (lf 1679437)) (node (lf 130857387475110) (lf 6272613642368306118676) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918820095555379332) (lf 3441003) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131661) (lf 6715389554328785485864) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8412670172889455689804) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332299202606) (lf 7674737335355692335136) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 117110136283283) (lf 15033491552) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282282134) (lf 9150422824656682041388) (lf 12282282134) (lf 12282282134)) (node (lf 12691900407449987498008) (lf 9371981935014948159574) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 958565)) (node (node (lf 85837127663781805736230924) (lf 1008906378532012056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 8633995059783214399540) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (lf 1157564758855909600))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 8412535038512355262492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 9371999934020294885434) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564976683) (lf 7674566193072293806102) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 102265856147496) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 9150611993433217990732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452495) (lf 972870984980430890) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84023517546404981246148614) (lf 1117009264881107028) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 8855355984270085161004) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967005339) (lf 9150666047623862812768) (lf 14967005339) (lf 14967005339)) (lf 2039929)) (node (node (lf 1302559) (lf 15704342552) (lf 1302559) (lf 1302559)) (node (lf 15369543813) (lf 8634103146174271488052) (lf 15369543813) (lf 15369543813)) (node (lf 123709890961569) (lf 7674728314962298044424) (lf 123709890961569) (lf 123709890961569)) (lf 3195149))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 7822338307344378200092) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 131955623329876) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 7674755344256643710998) (lf 1941613) (lf 1941613))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 9150503887250951602216) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8486511196778003169364) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510795824) (lf 8781560013969997512772) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910025) (lf 963856087935844376) (lf 1677910025) (lf 1677910025)) (node (lf 11658617006051033448476) (lf 8634103141776224976940) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810645) (lf 9150666053121420951658) (lf 1810645) (lf 1810645)) (lf 893021)) (node (node (lf 1826975) (lf 1117009263874179096) (lf 1826975) (lf 1826975)) (node (lf 127008023044291) (lf 123157516910646) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (lf 3293463))) (node (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573325) (lf 126459138850916) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 7674638252865355120666) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 10470088732) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 7527082324569524437036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999917878962176150) (lf 9371999948313946046548) (lf 999917878962176150) (lf 999917878962176150)) (lf 974947)) (node (node (lf 10537361555) (lf 810742494416699416) (lf 10537361555) (lf 10537361555)) (node (lf 139650460467374) (lf 8486340042399976734772) (lf 139650460467374) (lf 139650460467374)) (node (lf 15101321423) (lf 1071944680097038368) (lf 15101321423) (lf 15101321423)) (lf 14093884496544902529118)) (node (node (lf 1368227) (lf 1053968763756265496) (lf 1368227) (lf 1368227)) (node (lf 118761216065672) (lf 9150539923744552026166) (lf 118761216065672) (lf 118761216065672)) (node (lf 61029942616135) (lf 8781442889593360089100) (lf 61029942616135) (lf 61029942616135)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 1335429) (lf 1335429)) (node (lf 15369347205) (lf 98966515908636) (lf 15369347205) (lf 15369347205)) (node (lf 51132458688581) (lf 7896161328929044070458) (lf 51132458688581) (lf 51132458688581)) (node (lf 57731273498665) (lf 8781370836397368541204) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 3162479) (lf 385041) (lf 385041)) (node (lf 11068532865973856059404) (lf 8633850937998068514856) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090831) (lf 7674755349754201849888) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136283269) (lf 15704580202) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691323417) (lf 123156845821996) (lf 3691323417) (lf 3691323417)) (node (lf 15101272279) (lf 9372062999808240975958) (lf 15101272279) (lf 15101272279)) (lf 2007269)) (node (node (lf 86322065875085) (lf 1144014369366392856) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 8265096207105371308084) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 5903651732698609958920) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3195211) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774371) (lf 8633913981795782049820) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 123158993305676) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 7231916392896497319958) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 9150621000632472748108) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855513644349823500462) (lf 7674737344151785357360) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 8265096202707324796972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122060556353690) (lf 9150621013826612281444) (lf 122060556353690) (lf 122060556353690)) (lf 140754200461528)) (node (node (lf 2080595991) (lf 954875276826345496) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 8634112153373526245428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 5682263784414951669772) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 8633995046589074866204) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 125358687682646) (lf 14966972619) (lf 14966972619)) (node (lf 7315742765) (lf 972859989864153110) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8634040089182418419752) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151126) (lf 9371954912317672259668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 7674755370644922777670) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797333) (lf 1053928081825431576) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 8855473077860397006892) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 74775045931016) (lf 15101305037) (lf 15101305037)) (lf 2105589)) (node (node (lf 10625473221738958618640) (lf 1035945568885194776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564253893) (lf 131953610063926) (lf 14564253893) (lf 14564253893)) (node (lf 15772442819) (lf 7674521151578461880332) (lf 15772442819) (lf 15772442819)) (lf 3277083))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 9150593952646429409308) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101206733) (lf 139653278580836) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 936833391868379162) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 1116978478555529244) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8633886968994110799916) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8412724221582542372950) (lf 1777753) (lf 1777753)) (lf 1007699)) (node (node (lf 12550627475) (lf 1080958476085461016) (lf 12550627475) (lf 12550627475)) (node (lf 1144016572148727966) (lf 117659824472116) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 140202833862871) (lf 118755511042136) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902529118)) (node (node (lf 15235080355) (lf 1117021358502264856) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9371909859828724056118) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 8781541968785162420236) (lf 56631493189671) (lf 56631493189671)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 12148121763) (lf 7822176177757792567324) (lf 12148121763) (lf 12148121763)) (node (lf 13758980291) (lf 116560715481146) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526599) (lf 8781623033578455236620) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (node (lf 837765199746654370) (lf 9371972895929856196636) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 132505178579089) (lf 131957099724906) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574823) (lf 7453277327278972731424) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29139004497941) (lf 1008905281637974068) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074901) (lf 8412535047308448284716) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348761) (lf 8486529212276024311894) (lf 53332287348761) (lf 53332287348761)) (lf 111830139851395718072385586)) (node (node (lf 33537319477275) (lf 1026919677798285336) (lf 33537319477275) (lf 33537319477275)) (node (lf 13356277955) (lf 131953475846196) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 7453115184498247565320) (lf 17114587351) (lf 17114587351)) (lf 140754603065566))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 1026919682362589316) (lf 8633886960198017777692) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 100344827939109294114947140) (lf 8486529196882861523002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454227497) (lf 8781650059574266019860) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647199) (lf 3375473) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 8855247895680004816936) (lf 11611234445) (lf 11611234445)) (node (lf 1728659) (lf 8634085144969901506636) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 972865487422292000) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7822230220957683957892) (lf 954875280248963148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606745) (lf 136350985551916) (lf 8120606745) (lf 8120606745)) (node (lf 16711950553) (lf 8634112177562782056544) (lf 16711950553) (lf 16711950553)) (lf 8121147479)) (node (node (lf 121506572181645) (lf 1144016568389681176) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311491) (lf 9150539922645040398388) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600452128) (lf 6494001586253917896712) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 136353133035596) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 8781442895090918227990) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 8265105231896812109908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 909823888732012592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 1144040758250029158) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548349) (lf 9371900847131911159852) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9150666049822886068324) (lf 6510321749) (lf 6510321749)) (lf 1040507)) (node (node (lf 1319071) (lf 1144026463994478616) (lf 1319071) (lf 1319071)) (node (lf 12027736550504854511622) (lf 9371999930721760002100) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683)) (lf 3326223))) (node (node (node (lf 9740061028098481635332) (lf 3490135) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653543) (lf 8412670146501176623132) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 139652339056726) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 7305631313796454940698) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 85770966892568) (lf 11879587985) (lf 11879587985)) (node (lf 97318390276241) (lf 9150611973642008690728) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441649815) (lf 9371972926716181774420) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 972886378143219782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959257) (lf 11274616856) (lf 5972959257) (lf 5972959257)) (node (lf 12550856863) (lf 9150666019036560490540) (lf 12550856863) (lf 12550856863)) (node (lf 1826911) (lf 720652914447876108) (lf 1826911) (lf 1826911)) (lf 2007261)) (node (node (lf 88521290514576) (lf 1035951066443415576) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564335813) (lf 8412634131997808754742) (lf 14564335813) (lf 14564335813)) (node (lf 13134604257418583777378) (lf 7305631306099873546252) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3178785)))) (node (node (node (node (lf 286731) (lf 3391797) (lf 286731) (lf 286731)) (node (lf 11611218053) (lf 6641602571436743295004) (lf 11611218053) (lf 11611218053)) (node (lf 15772278987) (lf 126456320278586) (lf 15772278987) (lf 15772278987)) (node (lf 130857387704518) (lf 7305604288900155785236) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 112711552835717) (lf 3309929) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053944579064422562) (lf 9371999917527620468764) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 132506252353681) (lf 139654083887216) (lf 132506252353681) (lf 132506252353681)) (node (lf 61030076833839) (lf 8781442900588476366880) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 12214919222) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 102266124582956) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 9371972927815693402198) (lf 66526426865689) (lf 66526426865689)) (lf 16376414418)) (node (node (lf 33537050976269) (lf 918834384642424856) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 8265060178308352278580) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 5903624711100845686792) (lf 140202699579599) (lf 140202699579599)) (lf 17249018097))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 7527091322972686172188) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 8634112156672061128762) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044840) (lf 8781343815899115896854) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 7822239234749645635624) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 8486529206778466173004) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994799) (lf 972868785957175334) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47832447000599) (lf 1008922873824018516) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511308763640348606488) (lf 8412634126500250615852) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 14832787659) (lf 8855491120846208843872) (lf 14832787659) (lf 14832787659)) (lf 8523800631)) (node (node (lf 8117414157133615939724) (lf 15033171992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758931077) (lf 8486511179185817124916) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490649) (lf 792708308187611144) (lf 141302345490649) (lf 141302345490649)) (lf 3293449))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 131951865233436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 125358553464916) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458493610) (lf 7674737329858134196246) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 1433767) (lf 7822338313941447966760) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 9150548947436481200212) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768329) (lf 10469212184) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074925) (lf 9150548925446248644652) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 9150639029324633423974) (lf 6241820701) (lf 6241820701)) (lf 1007709)) (node (node (lf 14966579355) (lf 1035944469373550616) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 112162400469046) (lf 15503777987) (lf 15503777987)) (node (lf 15504023779) (lf 7969660049559096819724) (lf 15504023779) (lf 15504023779)) (lf 3211543))) (node (node (node (lf 11342585993) (lf 3342687) (lf 11342585993) (lf 11342585993)) (node (lf 96768366002312) (lf 9150539909450900865052) (lf 96768366002312) (lf 96768366002312)) (node (lf 12396716473473078771728) (lf 131956428636256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726093) (lf 720660609754202138) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 1105944) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 9371999924124690235432) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976533143) (lf 9371981933915436531796) (lf 122609976533143) (lf 122609976533143)) (node (lf 974965) (lf 972891875701358672) (lf 974965) (lf 974965))) (node (node (lf 10404224882845061103626) (lf 1053934678895296536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17114259631) (lf 7527091336166825705524) (lf 17114259631) (lf 17114259631)) (node (lf 105785658228184424395685918) (lf 720657312091734036) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1810621)) (node (node (lf 123156108116112) (lf 1053967664244621336) (lf 123156108116112) (lf 123156108116112)) (node (lf 118761216065732) (lf 8412670160794827784246) (lf 118761216065732) (lf 118761216065732)) (node (lf 15369789637) (lf 7305703363693911605260) (lf 15369789637) (lf 15369789637)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 15369314437) (lf 8633850931400998748188) (lf 15369314437) (lf 15369314437)) (node (lf 44535388921925) (lf 139650460008506) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071983720075411622) (lf 7305631310497920057364) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891648401540) (lf 3457387) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538124898317) (lf 94569274638376) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 8486457149184428113996) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 7969885240535582031904) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516339626117) (lf 15301927012) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421737) (lf 112161729380396) (lf 3691421737) (lf 3691421737)) (node (lf 123709622509781) (lf 9150639020528540401750) (lf 123709622509781) (lf 123709622509781)) (lf 958549)) (node (node (lf 88521223397525) (lf 1026920777309929496) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 8855355988668131672116) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051153) (lf 6493929528659879837704) (lf 53332690051153) (lf 53332690051153)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 9371765730346996776988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898132620) (lf 9372062984415078187066) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076604459) (lf 7969714098252183502870) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 9150422822457658785832) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 9371972922318135263308) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 7305793455477668479024) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517546408279848181766) (lf 1144030862645379156) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 14966939803) (lf 9372026976508780085344) (lf 14966939803) (lf 14966939803)) (lf 8121147497)) (node (node (lf 2214846491) (lf 16107044888) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 8855464075059188760628) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 7674755336560062316552) (lf 123709622460577) (lf 123709622460577)) (lf 3244301))) (node (node (node (lf 1122439) (lf 3391829) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 8265060165114212745244) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966989007) (lf 136353669906516) (lf 14966989007) (lf 14966989007)) (node (lf 7584194667) (lf 7969930271034297679894) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 8265096200508301541416) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 8634085149367948017748) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312604388730732592) (lf 8781587035567761784900) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48929945346057) (lf 1008892084880637976) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 8855464070661142249516) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 9372026982006338224234) (lf 1810637) (lf 1810637)) (lf 892989)) (node (node (lf 1318945) (lf 1144030862041055256) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 125356540198966) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 5903633720499123699724) (lf 15772475619) (lf 15772475619)) (lf 3326231))) (node (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 8486511165991677591580) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178595533) (lf 128658162139236) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177901) (lf 891797395594592282) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 954848891969896476) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 7822230229749414133804) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 972895731106496662) (lf 9150666041026793046100) (lf 972895731106496662) (lf 972895731106496662)) (lf 974931)) (node (node (lf 12550643867) (lf 11543085080) (lf 12550643867) (lf 12550643867)) (node (lf 139650460467358) (lf 9150422829054728552500) (lf 139650460467358) (lf 139650460467358)) (node (lf 17114603743) (lf 96765278486576) (lf 17114603743) (lf 17114603743)) (lf 1720444884832141422)) (node (node (lf 1400995) (lf 1117019159478976536) (lf 1400995) (lf 1400995)) (node (lf 118761216049288) (lf 9371900852629469298742) (lf 118761216049288) (lf 118761216049288)) (node (lf 61029942616103) (lf 7453376395475658784780) (lf 61029942616103) (lf 61029942616103)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 1597573) (lf 1597573)) (node (lf 15369412741) (lf 7527082315773431414812) (lf 15369412741) (lf 15369412741)) (node (lf 42336231399437) (lf 8265096210403906191418) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642343) (lf 7674755343157132083220) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 3244399) (lf 647185) (lf 647185)) (node (lf 11068532865974057410572) (lf 8855211866882985787432) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1761491) (lf 9371900864724097204300) (lf 1761491) (lf 1761491)) (node (lf 132507192090799) (lf 8781559994178788212768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733704834072708) (lf 16107044871) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120623145) (lf 125355869110316) (lf 8120623145) (lf 8120623145)) (node (lf 136904298930391) (lf 8634103170363527299168) (lf 136904298930391) (lf 136904298930391)) (lf 2007253)) (node (node (lf 103914386186381) (lf 12482723864) (lf 103914386186381) (lf 103914386186381)) (node (lf 13758931139) (lf 8412670159695316156468) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800657) (lf 7969687068957837836296) (lf 53332555800657) (lf 53332555800657)) (lf 3449251))) (node (node (node (lf 1122437) (lf 3244363) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 9150422815860589019164) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465227) (lf 125358016593996) (lf 5436465227) (lf 5436465227)) (node (lf 109412288167125515646877738) (lf 7305703369191469744150) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 117659019165736) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 9150639015030982262860) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762365821102) (lf 7969885249331675054128) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782210711) (lf 1026943869403299936) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107371) (lf 8412670155297269645356) (lf 12685107371) (lf 12685107371)) (node (lf 122060556288154) (lf 9371981942711529554020) (lf 122060556288154) (lf 122060556288154)) (lf 17181909236)) (node (node (lf 6375596059) (lf 963882476215304216) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 8855473082258443518004) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 5903624713299868942348) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 8855355975473992138780) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 126458199326806) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 8781623039076013375510) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795094032) (lf 9150548923247225389096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441748167) (lf 8486529211176512684116) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 8781560015069509140550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677893641) (lf 1080949679992307736) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 9150620983040286703660) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 666609718516678668) (lf 15101304989) (lf 15101304989)) (lf 2105581)) (node (node (lf 87046200935750735069642768) (lf 1080981565829988376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 136351656640566) (lf 13356277897) (lf 13356277897)) (node (lf 15772442787) (lf 675616916899020812) (lf 15772442787) (lf 15772442787)) (lf 3326235))) (node (node (node (lf 80999653353768227677749252) (lf 3424613) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8486529180390187106332) (lf 129204227498147) (lf 129204227498147)) (node (lf 16174948557) (lf 128658296356966) (lf 16174948557) (lf 16174948557)) (node (lf 8855504637150434525356) (lf 972862188887408666) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 11275395112) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 8634085150467459645526) (lf 53332287348821) (lf 53332287348821)) (lf 1007667)) (node (node (lf 837756402579759250) (lf 1116987273641295896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1597507) (lf 123157382692916) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 5460866824533992112136) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887647)) (node (node (lf 15235113123) (lf 1117024657037197336) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094859710474) (lf 8634085132875273601078) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 61029808136231) (lf 8781559983183671934988) (lf 61029808136231) (lf 61029808136231)) (lf 3391789))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 15369347235) (lf 8264898035527627112476) (lf 15369347235) (lf 15369347235)) (node (lf 129206375243971) (lf 117660227125306) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 5903633724897170210836) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053937981860438178) (lf 9150620974244193681436) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16175079633) (lf 136355146301546) (lf 16175079633) (lf 16175079633)) (node (lf 62129856897103) (lf 7674638256163890004000) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190542357) (lf 1053941277911760948) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950764785684) (lf 8633895976193365557292) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526426882073) (lf 8634103164865969160278) (lf 66526426882073) (lf 66526426882073)) (lf 2007267)) (node (node (lf 15944730714125) (lf 1080962874132037656) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 136351522422836) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 7674476113383164837896) (lf 14967038111) (lf 14967038111)) (lf 17249067257))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 1026919682631024772) (lf 8855247889082935050268) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 100344827939109294114947084) (lf 8634103149472806371386) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738601) (lf 7674539171474529533974) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647215) (lf 3408241) (lf 647215) (lf 647215)) (node (lf 15906218155) (lf 6863008542915004121128) (lf 15906218155) (lf 15906218155)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 8781623044573571514400) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248516) (lf 1008918473160097799) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120508441) (lf 139649520484396) (lf 8120508441) (lf 8120508441)) (node (lf 1117015867454570708) (lf 8855473106447699329120) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8121147447)) (node (node (lf 6936696433977169445004) (lf 13690830872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 9371900851529957670964) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944727638820388896) (lf 747672311913824264) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211529))) (node (node (node (lf 1220741) (lf 3490125) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 125354795368476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6375989323) (lf 139651667968076) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 7453367393773962166294) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 8412679184486756958292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 972874283515314224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551422750854) (lf 1144046255808168048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 8486466138791496826924) (lf 4094124085) (lf 4094124085)) (node (lf 6510321741) (lf 9372026978707803340900) (lf 6510321741) (lf 6510321741)) (lf 1007723)) (node (node (lf 14966595743) (lf 963886874261880856) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 102266795671606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (lf 3195157))) (node (node (node (lf 9740061028098951421958) (lf 3342681) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342766217) (lf 8486457122796149047324) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192781) (lf 125359358771296) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 7453205266386399789082) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027071633) (lf 98965106622488) (lf 14027071633) (lf 14027071633)) (node (lf 132503030833321) (lf 8855473075661373751336) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 8634112170965712289876) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107209818288) (lf 8781623065464292442182) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893705) (lf 954855485616750616) (lf 5972893705) (lf 5972893705)) (node (lf 17114292407) (lf 9372026947921477763116) (lf 17114292407) (lf 17114292407)) (node (lf 69825498701911) (lf 792710508485935116) (lf 69825498701911) (lf 69825498701911)) (lf 2007229)) (node (node (lf 123156108132508) (lf 1080987063388209176) (lf 123156108132508) (lf 123156108132508)) (node (lf 14027366537) (lf 8486421108292781178934) (lf 14027366537) (lf 14027366537)) (node (lf 13134604255219359170628) (lf 7674566187574735667212) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3244321)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 15369347241) (lf 94568469331996) (lf 15369347241) (lf 15369347241)) (node (lf 15772246211) (lf 128655343566906) (lf 15772246211) (lf 15772246211)) (node (lf 130857387704486) (lf 7969687075554907602964) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552966797) (lf 3359083) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 9150666010240467468316) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906966672) (lf 139654620758136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 110621361578709332567834670) (lf 7305793446681575456800) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339626131) (lf 12483354682) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 8412553061706957799468) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 8634112172065223917654) (lf 66526963769369) (lf 66526963769369)) (lf 2007157)) (node (node (lf 85837127663781805736280084) (lf 954863182198259736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 8412634130898297126964) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 7969660047360073564168) (lf 140202699579551) (lf 140202699579551)) (lf 17249018081))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 7822239228152575868956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 8855491099955487916090) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196226605860028456) (lf 6493974572352735019030) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486540) (lf 8412535045109425029160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995510293) (lf 8634103159368411021388) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485263) (lf 7305703380186586021930) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84022336846697872777953286) (lf 1053958870097805396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058061467672) (lf 8486421102795223040044) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 14832722075) (lf 9150639026026098540640) (lf 14832722075) (lf 14832722075)) (lf 7986798679)) (node (node (lf 8117414155484147122316) (lf 15301640216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369674949) (lf 9150593965840568942644) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179297) (lf 8781442887394336833544) (lf 123710025179297) (lf 123710025179297)) (lf 3326217))) (node (node (node (lf 188423) (lf 3293521) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 136349911810076) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 126458065109076) (lf 7449862223) (lf 7449862223)) (node (lf 1062978719843958954) (lf 7969885235038023893014) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8265060171711282511912) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 9371909876321398472788) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992464) (lf 891820485338775620) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 918820090991050776) (lf 2214797335) (lf 2214797335)) (node (lf 4094074909) (lf 8634085127377715462188) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 9150666050922397696102) (lf 6241755165) (lf 6241755165)) (lf 1007677)) (node (node (lf 1302679) (lf 1053958868151468056) (lf 1302679) (lf 1302679)) (node (lf 15503843527) (lf 116560447045686) (lf 15503843527) (lf 15503843527)) (node (lf 15772459235) (lf 8191020978444014092300) (lf 15772459235) (lf 15772459235)) (lf 3227927))) (node (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 9371900838335818137628) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755344) (lf 136354475212896) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 15906726061) (lf 8781370839695903424538) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 116557292929048) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026328744) (lf 9150666016837537234984) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 999917878962176198) (lf 8855491114249139077204) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 958547) (lf 8781623070961850581072) (lf 958547) (lf 958547))) (node (node (lf 10671595675) (lf 1080956277062172696) (lf 10671595675) (lf 10671595675)) (node (lf 17114259615) (lf 8412535051706494795828) (lf 17114259615) (lf 17114259615)) (node (lf 12913288357382309134366) (lf 720657312494387220) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 1153055660864929980)) (node (node (lf 1335331) (lf 1080989262411497496) (lf 1335331) (lf 1335331)) (node (lf 114362498449544) (lf 8486457137089800208438) (lf 114362498449544) (lf 114362498449544)) (node (lf 1099008066820260036) (lf 7674638245168773726220) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 12148121733) (lf 9150359765465805717532) (lf 12148121733) (lf 12148121733)) (node (lf 51132727140427) (lf 8633995063081749282874) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243941) (lf 7969714097152671875092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453707908) (lf 3506539) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11068532865974057410602) (lf 7527046293573482151976) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1745107) (lf 8634031101774372962380) (lf 1745107) (lf 1745107)) (node (lf 132507192090855) (lf 891800694129475616) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670533) (lf 15436144742) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421721) (lf 116559775957036) (lf 3691421721) (lf 3691421721)) (node (lf 14564384981) (lf 9150666042126304673878) (lf 14564384981) (lf 14564384981)) (lf 958517)) (node (node (lf 88521223397517) (lf 1053942375476805656) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 9371864822732938641460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 7969669054559328321544) (lf 53332690018385) (lf 53332690018385)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 102265050841116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 720658410730946582) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 9371783751342576058408) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 8634112166567665778764) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372026984762366017742) (lf 7674728336952530599984) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104750433446281258) (lf 9371864818334892130348) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14161633435) (lf 9372063005305799114848) (lf 14161633435) (lf 14161633435)) (lf 8121032793)) (node (node (lf 2214846487) (lf 16643981336) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 9150611980239078457396) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 972852293282758664) (lf 141302345441441) (lf 141302345441441)) (lf 3260685))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 8412634117704157593628) (lf 2751782921) (lf 2751782921)) (node (lf 16040730831) (lf 139652204838996) (lf 16040730831) (lf 16040730831)) (node (lf 7315742821) (lf 936831192845123606) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 8486457129393218813992) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363537) (lf 972885278631592004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972893719) (lf 1026906483658555416) (lf 5972893719) (lf 5972893719)) (node (lf 12685107373) (lf 9150611975841031946284) (lf 12685107373) (lf 12685107373)) (node (lf 1810589) (lf 9372063010803357253738) (lf 1810589) (lf 1810589)) (lf 761917)) (node (node (lf 53328528793629) (lf 1008923970718318616) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486466157489704943750) (lf 126456051843126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 7231799293808627335180) (lf 15504007363) (lf 15504007363)) (lf 3195163))) (node (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 8634085118581622439964) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 131956697071716) (lf 15101206735) (lf 15101206735)) (node (lf 15906676941) (lf 8781541976481743814682) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1008892087498440732) (lf 10403094675) (lf 10403094675)) (node (lf 1080961228892078224) (lf 8412526040109193527340) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 999917878962077846) (lf 9372026969911710318676) (lf 999917878962077846) (lf 999917878962077846)) (lf 974899)) (node (node (lf 10671579283) (lf 954857684640038936) (lf 10671579283) (lf 10671579283)) (node (lf 139650460401822) (lf 112162266251316) (lf 139650460401822) (lf 139650460401822)) (node (lf 15101321375) (lf 1071953476190060592) (lf 15101321375) (lf 15101321375)) (lf 1720444884832141406)) (node (node (lf 1859747) (lf 1144040757645852696) (lf 1859747) (lf 1859747)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 7674737324360576057356) (lf 57731273252903) (lf 57731273252903)) (lf 3326247)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 810742502202294404) (lf 7822230220953321111580) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 51132727140421) (lf 8634031091878768312378) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243881) (lf 7969930269934786052116) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253963) (lf 3285391) (lf 253963) (lf 253963)) (node (lf 11879686315) (lf 9150359772062875484200) (lf 11879686315) (lf 11879686315)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 140203907735783) (lf 7969930276531855818784) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954848892909928580) (lf 16107233392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120623129) (lf 126455380754476) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 8855464099248444571744) (lf 16711885015) (lf 16711885015)) (lf 2007221)) (node (node (lf 88521223348365) (lf 954865381221548056) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295802051) (lf 8486457135990288580660) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 6493974564656153624584) (lf 53332287299617) (lf 53332287299617)) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 112160655638556) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176132714901618730) (lf 7674638250666331865110) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 9371999943915899535436) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372026984762097385646) (lf 891809490222497840) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 819742003734659206) (lf 1053965467167572064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107355) (lf 8486457131592242069548) (lf 12685107355) (lf 12685107355)) (node (lf 120960373571738) (lf 8855491123045232099428) (lf 120960373571738) (lf 120960373571738)) (lf 140754200461528)) (node (node (lf 6375596055) (lf 1026932871938015256) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 9150620987438333214772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005126304) (lf 6124985642184786214924) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 9150503880653881835548) (lf 7046832169) (lf 7046832169)) (node (lf 14966972615) (lf 128657222615126) (lf 14966972615) (lf 14966972615)) (node (lf 7584194637) (lf 1071939182069088278) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (node (lf 97318524526761) (lf 9150593959243499175976) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748119) (lf 8634103163766457532500) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419117745) (lf 7969930297422576746566) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893717) (lf 1116978477548142616) (lf 5972893717) (lf 5972893717)) (node (lf 12684992669) (lf 8855491092258906521644) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (lf 2105565)) (node (node (lf 10625756950164884619280) (lf 1117010363385823256) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335815) (lf 139650191573046) (lf 14564335815) (lf 14564335815)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440925))) (node (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 8634103132980131954716) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432081) (lf 131956831289446) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 765699904562872352) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1080956277062172683) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9150395803058917769260) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 8855446079352376918102) (lf 66526426882133) (lf 66526426882133)) (lf 811091)) (node (node (lf 1286173) (lf 12080021528) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 125356405981236) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 5682227753418909384712) (lf 140202833862863) (lf 140202833862863)) (lf 17249067247)) (node (node (lf 11611218083) (lf 1144050653250650136) (lf 11611218083) (lf 11611218083)) (node (lf 12175328513094792527882) (lf 8486529194683838267446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 65427854647335) (lf 7969930265536739541004) (lf 65427854647335) (lf 65427854647335)) (lf 3457325))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 15369412771) (lf 8412471988117571960860) (lf 15369412771) (lf 15369412771)) (node (lf 15772262603) (lf 123157785346106) (lf 15772262603) (lf 15772262603)) (node (lf 127008828350631) (lf 7969669061156398088212) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 9371981903129110954012) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15101206673) (lf 139653681234026) (lf 15101206673) (lf 15101206673)) (node (lf 62129856897071) (lf 7969786161343779700768) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 1080962875676033076) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058197) (lf 8855256905078282829868) (lf 12685058197) (lf 12685058197)) (node (lf 66526963769429) (lf 8855464093750886432854) (lf 66526963769429) (lf 66526963769429)) (lf 2007251)) (node (node (lf 18143888187405) (lf 1144013269854748696) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 139650057355316) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 7969624018563054534664) (lf 17114587343) (lf 17114587343)) (lf 17249067249))) (node (node (node (lf 1597603) (lf 3195197) (lf 1597603) (lf 1597603)) (node (lf 1026919682631073924) (lf 9371756723147742019612) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 100344827939107644646129676) (lf 9150611983537613340730) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 7969687076654419230742) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81605370723245044590002182) (lf 3441009) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 100066832859176) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 9150593979034708475980) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773485287) (lf 1071944679627227168) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 1008918473160097803) (lf 1237015) (lf 1237015)) (node (lf 1405152774043533336) (lf 7822338316140471222316) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14967087307) (lf 9150621011627589025888) (lf 14967087307) (lf 14967087307)) (lf 8523800679)) (node (node (lf 8117288054694580748428) (lf 14227767320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295867589) (lf 8634040095779488186420) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212121) (lf 7305703361494888349704) (lf 123710025212121) (lf 123710025212121)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 126454307012636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731147) (lf 117661971955796) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690250) (lf 7674728322658879438870) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 1433771) (lf 136350717116456) (lf 1433771) (lf 1433771)) (node (lf 9003002017000365523092) (lf 8634040113371674230868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 8781623053369664536624) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143619768341) (lf 756690501989793816) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124077) (lf 8634040091381441675308) (lf 4094124077) (lf 4094124077)) (node (lf 6510321693) (lf 9372063007504822370404) (lf 6510321693) (lf 6510321693)) (lf 1007675)) (node (node (lf 10671579287) (lf 1008922871206674456) (lf 10671579287) (lf 10671579287)) (node (lf 13893165251) (lf 8412553067204515938358) (lf 13893165251) (lf 13893165251)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (lf 3227925))) (node (node (node (lf 9731907717) (lf 3277151) (lf 9731907717) (lf 9731907717)) (node (lf 97318121824393) (lf 8634031075386093895708) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396644407632502292496) (lf 126458870415456) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177963) (lf 7674566195271317061658) (lf 16175177963) (lf 16175177963))) (node (node (lf 14027202705) (lf 100064618266648) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 9150620980841263448104) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 8855473099850629562452) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153054011731607728) (lf 1071965570348154950) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1269787) (lf 963862685005709336) (lf 1269787) (lf 1269787)) (node (lf 17114292399) (lf 9372062976718496792620) (lf 17114292399) (lf 17114292399)) (node (lf 69825498701855) (lf 882782501033508876) (lf 69825498701855) (lf 69825498701855)) (lf 1941725)) (node (node (lf 1008894837821505680) (lf 1117015860944044056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564237449) (lf 7896161326730020814902) (lf 14564237449) (lf 14564237449)) (node (lf 13134604257418382426180) (lf 7969714092754625363980) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 12148088965) (lf 7822194192156302082076) (lf 12148088965) (lf 12148088965)) (node (lf 1053955576194228418) (lf 131953878499386) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 127008761233574) (lf 6125039689778361270292) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 774704907479523460) (lf 3391851) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 33538393350187) (lf 9372062967922403770396) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728595) (lf 8265096220299510841420) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 7674728328156437577760) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 14228185172) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282290327) (lf 8633913990591875072044) (lf 12282290327) (lf 12282290327)) (node (lf 12691792317210438565912) (lf 9150621006130030886998) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 991349)) (node (node (lf 85837127663780156267462668) (lf 963870381587218456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 8486421107193269551156) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918370892693662) (lf 5682272789415183171592) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17248952545))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8264961085922410414108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8117504253868195217548) (lf 9150639005135377612858) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 7305631311597431685142) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 3391859) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8633895973994342301736) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 8855464088253328293964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485231) (lf 8781541985277836836906) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84023517438318590189256710) (lf 1080980467862077524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 8633995055385167888428) (lf 1531963) (lf 1531963)) (node (lf 14967005387) (lf 9371999954911015813216) (lf 14967005387) (lf 14967005387)) (lf 7986798647)) (node (node (lf 8117414157133615890572) (lf 15435874328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295801989) (lf 8486529193584326639668) (lf 14295801989) (lf 14295801989)) (node (lf 123710025113761) (lf 7453367386077380771848) (lf 123710025113761) (lf 123710025113761)) (lf 3178765))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 139648446742556) (lf 3288670247) (lf 3288670247)) (node (lf 14027448523) (lf 128657088397396) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 891795196571336726) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 1958063) (lf 8855355982071061905448) (lf 1958063) (lf 1958063)) (node (lf 52232775720983) (lf 8412724220483030745172) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992432) (lf 8781541999571487998020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48930482233367) (lf 954848888546885656) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094009373) (lf 9150593961442522431532) (lf 4094009373) (lf 4094009373)) (node (lf 1843421) (lf 9372063008604333998182) (lf 1843421) (lf 1843421)) (lf 958557)) (node (node (lf 14966579351) (lf 1080980466318344216) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 117659958689846) (lf 15503909063) (lf 15503909063)) (node (lf 15369789635) (lf 666609717644263436) (lf 15369789635) (lf 15369789635)) (lf 3277079))) (node (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 8634040082585348653084) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448525) (lf 139653010145376) (lf 14027448525) (lf 14027448525)) (node (lf 16175177957) (lf 765696606027989018) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 810733703893778460) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 98967589650476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191327264458147414166) (lf 9150639019429028773972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007735) (lf 1071975465952804952) (lf 1007735) (lf 1007735))) (node (node (lf 102814874558611) (lf 1116985074618007576) (lf 102814874558611) (lf 102814874558611)) (node (lf 102266796621982) (lf 102266661453876) (lf 102266796621982) (lf 102266796621982)) (node (lf 15101321431) (lf 87969185464352) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 2886000675) (lf 1117018059967332376) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 8634031089679745056822) (lf 118760544960648) (lf 118760544960648)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 1204357) (lf 1204357)) (node (lf 15369412781) (lf 6715425576528734748700) (lf 15369412781) (lf 15369412781)) (node (lf 44535388921869) (lf 9150503897146556252218) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 720657311219318804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 3539307) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651596) (lf 8412490009113151242280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 8855392030659290234956) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735787) (lf 8781541979780278698016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 15435874315) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120623157) (lf 117659287601196) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043093) (lf 9372026971011221946454) (lf 136903762043093) (lf 136903762043093)) (lf 2040053)) (node (node (lf 103914654638235) (lf 1116992771199516696) (lf 103914654638235) (lf 103914654638235)) (node (lf 1613893) (lf 7896161325630509187124) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 675614717875765256) (lf 53332690018337) (lf 53332690018337)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 8412553052910864777244) (lf 100616656707747) (lf 100616656707747)) (node (lf 8707854109071898083468) (lf 117661435084876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261609002) (lf 8781370837496880168982) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 112161460944936) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 8855473095452583051340) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 7453376415266868084784) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488019) (lf 1080981567373705302) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104750433446281242) (lf 7896161321232462676012) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 122060556353738) (lf 8855473108646722584676) (lf 122060556353738) (lf 122060556353738)) (lf 13872496543863466164312)) (node (node (lf 6375612447) (lf 17046683672) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 9371972909123995729972) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191888) (lf 5534689831825006821388) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326221))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 8486421093999130017820) (lf 7046766631) (lf 7046766631)) (node (lf 13893198023) (lf 123159664394326) (lf 13893198023) (lf 13893198023)) (node (lf 7315742797) (lf 8781587010278994346006) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9150539916047970631720) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419363505) (lf 1071964470836527172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619751945) (lf 1035913683047514136) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 8634112148975479734316) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 9372063014101892137072) (lf 15101305045) (lf 15101305045)) (lf 14020074998952721350716)) (node (node (lf 53328528777241) (lf 1026938369496236056) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 128655075131446) (lf 14027382981) (lf 14027382981)) (node (lf 15504007331) (lf 7453160222693544607756) (lf 15504007331) (lf 15504007331)) (lf 3244315))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8855446047466539712540) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 136354743648356) (lf 16174948559) (lf 16174948559)) (node (lf 15906676909) (lf 8781559990880253329434) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 1080949681536499740) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8486313016404165951532) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 9372062998708729348180) (lf 999917328870719638) (lf 999917328870719638)) (lf 1007715)) (node (node (lf 12550660251) (lf 1008900880973791256) (lf 12550660251) (lf 12550660251)) (node (lf 139650191966366) (lf 116560312827956) (lf 139650191966366) (lf 139650191966366)) (node (lf 123710025162959) (lf 134704670769240) (lf 123710025162959) (lf 123710025162959)) (lf 1720444884832075870)) (node (node (lf 11476983971) (lf 1080992560946429976) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 9150548930943806783542) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808365639) (lf 891789699013197836) (lf 61029808365639) (lf 61029808365639)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 1026919682631073954) (lf 8264952078723155656732) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 44535388872717) (lf 8265105217603160948794) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 8191327227616722354196) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647179) (lf 3309935) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 98967321215016) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134419) (lf 8412724216084984234060) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058063) (lf 936836690403262496) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087519248530) (lf 16644104312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557105689) (lf 128654404042796) (lf 3557105689) (lf 3557105689)) (node (lf 15101272277) (lf 9150612004428334268512) (lf 15101272277) (lf 15101272277)) (lf 8523817079)) (node (node (lf 103914654638221) (lf 1053944574500093976) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369543875) (lf 8634031088580233429044) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517712) (lf 7969714090555602108424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 116558702215196) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 128656551526476) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 7969786155846221561878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 9150666036628746534988) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372022478413690945710) (lf 8781541988576371720240) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963857191810515078) (lf 1080987064931844192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550758555) (lf 8634031084182186917932) (lf 12550758555) (lf 12550758555)) (node (lf 122059885199514) (lf 9150639028225121796196) (lf 122059885199514) (lf 122059885199514)) (lf 16712106200)) (node (node (lf 10805829787) (lf 1035940071326973976) (lf 10805829787) (lf 10805829787)) (node (lf 12027736546106338197510) (lf 8855491096656953032756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397715736690848) (lf 6272559594774731063308) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3408215) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 9371864809538799108124) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 131955757547606) (lf 16040714439) (lf 16040714439)) (node (lf 7584194605) (lf 6493974574551758274586) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456905) (lf 3506559) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 8486529186987256873000) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 8855464092651374805076) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153054011731837136) (lf 936857581124190278) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214797321) (lf 1144000075715018776) (lf 2214797321) (lf 2214797321)) (node (lf 851282596235411612) (lf 9150638997438796218412) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832803997) (lf 666609718919331852) (lf 14832803997) (lf 14832803997)) (lf 2105533)) (node (node (lf 123705863954589) (lf 1144031961552699416) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027382921) (lf 7822338321638029361206) (lf 14027382921) (lf 14027382921)) (node (lf 1876069) (lf 7969687071156861091852) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 112709673787525) (lf 3506533) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167055019) (lf 8855464061865049227292) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353741) (lf 136354877866086) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929895) (lf 7231916398394055458848) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 945840594210685075) (lf 12080701492) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4094074931) (lf 100067101294636) (lf 4094074931) (lf 4094074931)) (node (lf 48934106603545) (lf 9150593984532266614870) (lf 48934106603545) (lf 48934106603545)) (lf 811059)) (node (node (lf 18143888236565) (lf 954862082686615576) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 126455917625396) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 5903588682303826657288) (lf 140202833862815) (lf 140202833862815)) (lf 17249067231)) (node (node (lf 12148088995) (lf 92369446043676) (lf 12148088995) (lf 12148088995)) (node (lf 13893214411) (lf 8634103147273783115830) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 936825695286984716) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p41781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee2823c1cb206d41166088b6f0646266a821c1c10179410601383b8a07f07c4110503d879e13ca3dfc2c90d7d029e3df80a6a077039c81cc451017940de073903588a602f23d7c7af00f940be22f80bc8f9b12142e047bd81be02f23dcc04b014e012c3dc87bd118622d43d187cd00ba40bc09650338d9211a2818c4850dd140be126830b048940b641687a2a057012c03a87971f7540a606d808ea04f3f7c0ee502587023ffa7d0cfa1014d3dfe15b8f7ea0471534788502181ce407280fc82f1073231441c501d857a02f280dc04b014e1ee446187a300c200147fa501985ce02f27d4c0a71f5204ba80bc30f06f1405602b82bf0179404e23f86e8a023010404a500f81c61702806c47d01793fee06584431ff53eee21d804b1f75402e02583bea013029c3dc88c3108e11a2803c48301794016164828a80bf012c003805e8f871f0c05350038086023a800c04b029604ba7ffc63307f93ff62cc8f1c9ff7097c3cac04b0f293fe63dc80a69fef012c0324ff59f0208ba7f9c1510fe53cee79d82da915f232c45787029ef33de40324ff18296032412882b30fe53fbe025805e9fdb012c018805e9fd716642354f918d820bca3f9c04b1f6621a43f9822d001e00147c84fb380961eac3e88fb29f433e841194fe985861afa7f3c055039e138409f4837905220da3d7c7af014d3c76053846b1e3a1ee23d2c2c30dbd00be017804b019205fc02f87a502153f9605582ea9ee7015c7b94fe3857e0baa7f0c8d9103f232c40f4fdf9f561f927eec84f10521eda7d3c0d905523e9a7edc1f7058a0a2a7eccfd90206041c5334fd9939a04244ac4fd7857e09127eac7571172232c4644faf815602c47d74fd38a3216ea7e8c3cf09ed1e7e3cf88589ee70afc7b948bb917a22ea3e0c7c1014d218e431887511bd214e46588528eeb1ca42b2877491ab0bec19b419d81ae06723e2c8d711aa3daa3d2c7c5118a1e92036c0dd00d93f3e22a80bc8f3303543cc4fcd81563dda3f7c8b50fdd1e9e45a87a69f97052c0ec481d809a029c7d481349007235c40e45b381ca16cc0f447f78fee200c16b47b1918a1ec27e4cf7b05ad3c4638187571e2222b27e3cfc30ee93f163878f6b1f871d5c78888d49f7b3be443b4f8b8e063e2c43b4fa78082023a7d0cfa70fdd1fae0278fbc8f5f1ee446187ae8f3300dc0474797906e029c3cc87c28f271fac3f987930f2e1e8c41a8fa090631ef40534795814e1ee43de87930f2a1e8c4188fa19f4201827e0c8b510613efe3f9886910693ef60f7822e9f770e041df4fb9870213541e24fb7858e0a2a7dac04d0196096c0a880a70f721ef43c987950f461f347d9c05d000604b2401c8c510053ec60e183749f5f00e40364fad889e02f27d2cfa5014d3eae45a87cc9efb033c7be4fa98f9a3e9e45a87bc9f4b1efc79a812c9f47029c36487c105b30b64403c797100d3e8600383be833b06747bb47c991861f227cfc05d1ef3029c7bc87a28fb322743ec4f9d83920dd27cdc2c706e93e367c687ea9f3306e40964f9791861faa7cac05300d91f5646287d49df702ac77d482d918620b23ddc0a70faa23143dd4f9385820dd23f8c0f302791f3e3e7889d0fe13e46096805d1f1f1f247c6c8c30f453e2e46b88ac9f131e5c3f94f8781760dd27c2c2cb06213e0e46c888f9196223a7c0c7f3014e1e5c3e04227858e0a1a10fc21f0032089a7bfc1ef04593df616a8f7b814e20047bcc8c30f713dde01f808e9eeb015c1658f7383e20912454c057059607c4123479d8f3a22a277dc0ad06e9221638f87730f433bec39b479b91aa236c3d0879b11462214367824f0c013dc627e8b1686e7118c216437186e602dc1b8473d8e360e9c2ae84c08a2f1c6c28b873c83f307e4385479f8f3e23027b7c54703ae16827b6c083086d3dae38f8f2e9017232c40543098e3a0c227b4c1d106ea02ec2c74f678e2e1e2c39c4f659e5a00a27b1c5a10e261244438885509613d8602082209ebf1cac3ba4f5d90a6232c4374f2f8e861dd2406c7571e5e20327adc4630dbd22c645887028fbb1f7442ac8bd10a91cee38b873a9eb3038c1754f578ab606aa42ec8d710b93d567a8870a9ea722f44064f51804600942ee4f4f8ac2020c0f081aa9e9b07ec16482849e970b1c1414f49858a0a127a3c66b0aa6101c21647718e861dc436688d511ae228a7a2c7850e753d0e1a081f31e830b1c14242a183e60a8414144e589d6139407f4f3f80a6037c134806c996f3cfc65b86150c4232e265bccbf0c2e32da79fccb1195e186c6554f3d85ae3cee3f588c310013ce61aa83409e6f20cc79ac89d0f9d02d605a80289e671c442f48f318eae21ec797c8bd11993cb60fa870a9e571b7c37482c31e53118405e4f278ab210ca792c0f302393c8e2ac843683d702a405881e683cb07ac05581e48e832c8c1aa8c108a47148c3a04f218e2e1cf278fc82d1e3b230c4234f1b85861af2277c3d709dd3c6610d820700513c5e33c87071e2b15841ae876c9e2715843b64f1191ae231a787c1f705053c3645c8879919621e2785c2951e131d5c3fe88ab119d3c1e38386791e0b15643b64f038e0e044c1844f018c123bca77fc0f701fa06a277ec475090e02f277dc8b71df3235c46a4ef7869e2c8277ac497093200a2779c1f7058a092a778cabb0a022af239bc70f0e6d) (q (ReplayFast.packedGroup 6 0x124c26147f9911a1fe2896c4791e8d44ae28f84c0a25309f479c51278d0218e2892c5cd0c8d448e2a984070a6d44862aa9118a23f1f7c466511d90a61594437859ea2370e5c260511982e614e288bc7690ebe1b7a88ac8550961444e1d48436a2230e5c2f0510f822a131a886c5d10b9e00a2885c88d118d442624a8536a0330b7c80c510786aa1db2882c6a50d4602f4880848b0b79440e35280bca20307840ef80bca1ff0b3c35c50fd8a3e16da87dc3d7098143e613e86489fab3f5439b50f380ea01bc87950f78c761cdc87ac8bb112143ce2328424a1e3114c24580bca1df171c31d50ed822e130a875c45b0d7143a602788351f823e24418800b045d439e03a844710e9439606b80bca1c7005c10e50e18aa614f286fc25f070243761df902d00c1436e0e280e52069436602684d511923cdc09a50d78062032c12f8060a1ab174c32350d3818a106c01a807ca1a3031420d80350f5d433e2ad81aea19b00c41df90cba05a3fba864c4550d71431e2c090c5893614da861c1c701f205ea860c679086916fe36285f10d1d16e62df875d0b7142fe3858f2d0052173c11250bd8936153c2b78536a17703d40df819302f5031e0638035083e01f285cc7350c5542de0bd80fd0a6d42b63c490aca16b07040f447fd8bb61ff2859c6030e1542c62ee870aa15f157c3b650ad8a3215e42db50ab81c6078a1c6c38f071a1c2a854c8370779429e2ac842c9f1b3e341174fbf9f7e08ba852c2551efd428e3518782901b203418250a180aa073405e509f839e04f284ec66b0c99426e2e685eca133199c34b864aa0870dd41ab83408dbb015482146db8dba1b6c3b650978ce21db23dac1d106dd07662ae876c80f701ec3da87e703b1425616081d1206d1ece0e887b2a1271454249873ca1230df41de508f8d3202f2846c1cd00aa415a845c22f2113004c1df508588c24212794c30b04651f1e15985f30d8e1a3a3d9c2cf1e51042e03d810b0f8e1eca843c6670c9942163c0907ca1070c347cc50819e5a08827efc597099e076c7ef812e9e7b0acc2f986c71e7a08ba83fc4d5026941f616786bca0f704340ff8028a0f30c2c1b7507787060f5283ac5ef07a941ce7968224a0e30dbc1678782a0df17d4836c37d077d41ae22883d48fe307343f8432790320c9a834c2cf205d1fde23d86e884e30ac43fb8270a0cf0b3c3be8374a0cb1fbc425419f833e023a831c66b0ed941863c082cf06ed417e79885e6a0bb008c1848224a0771f247cc502b8f4e3fda812c43d10e9402e33682aca0030e241c3870a9fff01747c78f989ff71e147904ff98f1215e43c14ff581ba00e47ca4ff1919a21cc2cf4feb8b5e07a27e3c14b1f313efe7df83be9f8b1cd41964fb98f4e0182032c04b00c91ee602b87b88f5f01bc3d74fa1809e3fd27afc04f1f41235e3a18fc691ab01d47fd48d3888640aa3c9c0510f25234621f8fea919f01d47ff48cb80ea4092464c4451f7100be077802e918b1d0c7e248c380b240ea45ec1b5200122d60da8ff0916310f480548ab8e8e2352442c743110922863a18f5e8a471c5c29140618096018202ec04b00b9018e02580628c7b1d1431e46398e8a18e231dc7450c7518de3a286368c6b1d1431a45e58e2217922f3c7110bcd08b6027822c80fb01bc03e427180e609c20b4c07102d105ae038816a878301441e043bf80a20efa03dc06f00f50fe603a83f8877b01441de43c580a20f121e1c051078508c60278230846b013c11a422f809e08ba119c04f046504d60268134825f01340974131809a04c2099c04d026504b6026812c87ef01d41fb43fb80ea0fea182c715060912d638984b489671c4c25944b18e2612c21fec07507f90cd63a3833486731d1c19c43378e8e0cda257c713095d1dce3a187728ef31d0c3bc47778e861dda44fcef7149517a638885e88bc31c442f045e38e22178a39cc7170e71227645e88b090c322f4430487b917a21ea44cc8cb119120fe465883e8ff7232c3fd4817916a205a3e3c8b50f8d21d64618ff89057230c44c482590562092409c82b10251ffe41587fe8fc320ac3f0487390ea21ca42cc87510b1211643a88448fbf21d43ef48939156224a443c8ab110d210e455884290fb22ac43e482791ae209a446c8d71119220646b8880905320a4450486b905221aa432c82910c9213e414884e90d321a444f488b90d2222a40dc8691035219e44e88669033227440c47e7913a1f9a1a8c8c506a11d5e4698756919b23443ab48c991921d5a463c8c70ead22ce4678756915b23343ab470391661c0a413c8ad0e050d4641383509eff013c7bf4f9981e201347cc505b81aa00dc7ca4fd780ae3f5a3bac7430ee901b6029806c9e8b1c5c7a24f0180ae3c02122c0570489092e02b824a8493015c124424780ae091a261c71b098504f602a813c828701540a1414580aa05120a0c055028104fe02a813e8bdb1c642f644c98e361322262c71b0989130638d84c0898f1c6c2634f0386b63c0a39fc7170e7d3bce02b8ef2a0b31e243b65057859e3f3a82ac1c10fe301543f847fd8bb200a20d3c8ab0ff906960d3876b03491ce628e873885ab033c16a50538cf210b2032c0cb00c90f5602c83d49fe709447f950518b1e413e24d853c9fe7032c7f9504d861a1fca41ec82910793cfe01d8f3ea09711ec2165049804a) (ReplayFast.packedGroup 6 0x1692958c17d238d0a8619d82a09bbf06d40678fa8830f0c2c8c6407b818601ea0bfc18702fe377a957c1bd255b135409752ab8aa610ca49cd1ab12714aa62af912ea54f17b438484c6a54b1a0c2ff479f8f3e1cda951c1ef1f411fae15b87eaa54319cc3b64db3829e06d40ee4d859b66106c6c2529f9172214c25a529d90663f0479a8831001204ba94dc5c70caa178a94cc70909e53c4e38e8f12a52f17142f05295836a36da6f1d2951cc606146f15295830e05fc6ee52938e3e1de2948c4070c8d4a3e33c808d086d473e1c083f69aff06e48e74d7d9afa35fc0c28d989afb061c0bf8d7ca51b02c405481e924fd4a2e3388667081d4376009800521b9489e17b8659244d4a2633785eca50f198c2f4527f80aa014c93f5285892212ba866c37d21994a0e0aa8d90a4ff381493f8159250305346c4527f80aa38140298d8b9b2205246c54e0582be056c0a88e04a4fb08d43e78134a3130d748c4527b80b2015c34e86109e270d6c78948ef853a0baa471c8ef11c549e602b8055062149de2e5860ea4eb041c8c0527384ce49c67ca80190489017e3d4883300be0ef2937c6430c8a182a936c2b31f4141360a8904c8f271e4c117526b857608ba7dccfb91095428e3c390a2a4d31aa42e9860aa02f0b2c80b5267815e02b43c086bea4cb0d5c7895263837203c409a419581ae06540475261893a49761c9870aa4ab02a41c2804700511b9e15b82348dc71b8c3ad86e6a4a7154c1ff90c697931c943c492531ff215e416792550a9e49745e4836d24b5497e92c870aa4bb1c941b28bd89fa73fe416785790f123f4c0e1925b8a3216dc8d58efca4ab0cbc2a79253093615e48b68ff9217a116c28c9254a4b3116c31f92578726103a92acff9059e15e43c491f709e246ac88090c2a1f715e43c485130b6e124c87d84eca4a71c8c62f5251890228868809242939322cc449863491e70fd431a48ed91da23cc4aa810714c523ce0818109139123b64c18a21020a2e6a471c8e311da042447248efa4a223bc08388f2a4a304140818900a49f015405e47dd80f20d3c3ee524d8d3a1e0a925c7210e6d4926249870aa0d70fbc83583f2a48f148439e52458b8e1782921c55b0b7949060e1919ea47f18d47c18778a47b1c7c39b51778a8645da91dc407086948e62e585eca46f211443f51598cb61a042e391590c6948d633f85c90c6948ce1ae8679011a0ab2918c39f076200a23eec1910fba12ca824c017209148be2478f10a45b21ec4534f8d9f1a0182915c85110ba1362914c54b020a481a913c72f0b923c42912c5430e26488e17d91de9bab488c6ec84131ba9488e20b841b1c8d4886168829aa43f468c2d0521da29e460228dc51b1e41486e77c87728e071c0c90cc859095d485e337876ca42b1584219521385a20a5a908c67d0ee5203e43e880ea41f155c289912ea41b111c34888690f81482e3ab87e1031d48262e385e2a40f124427f84b090b7204c42d5205892a14f2016c02d00b9480e459879d0d990ce632c826f067218dc410c89310414806459887d0bc147fe4498636a3fb09bc8fdd10b0c6d47e67e18772a3bf1d1c1a391dea3ef15e42dd51f58f3e12c28f9c79d116547c688a88aca3df453c25751ed8d2e1b928f5c70f0e6e22e443c88990dee178a8f4c1851bcd479e16281f7048d479615f81f104c6091a8f1c7430cb24786344889911b247128efc65904de231c4018334a3bb07ec38551db8ebe1d648ecc70b03f60d028ebc86f0b4112362c780ab091947562218381078a407c1fe51d38b5a163a8e8c5fb0785473e0788fa8a39b103c8e5c55322d9054e0a98132a39316542b551c783920cfc0bd51c58e4e1dca8e1c0e32383070c05e51bf81c646f60e280bc9d530af414e81f3050536ae01291991dea04726d2cda51b56095475451bb81ba46e601d8f949b4b0974127825b1b4946de32d91828f8b1f1445b51b5879200a28d5c055235546ce24d9118a1db156c289849321d946c62e385e6a35f105c2098dc2a197432c1de51ad9b96054c6db51ab80b213d28d4c0e501ae37228d3c6090495469631983f8a34721cc46651a1819a10ec7d4519f858e02f2076c0ed01e236e27d4c04d1f5146760248028a3371e243c151998baa1c2a8cbc0af015a1e0435d5195810a0ab28c9c44b0be20efa8c8c6c905b5463e1ad8308a31b072419f918b858e0dba17ac33f1e950bb617a80ad05d946262b0808d035d3c6e2308f1aa30f1d548c0856510a23be43bc51858aaa1db27b1c75509f63d8a8c1c5c50bc5460624884fb096145fe3008881910221da8bbc49122ed45f63aa84fb0aca1dd48bdc5a122f321cc46f517789f61dd4258885511b545d63128736a2e7155c3b651718aae13028b7c78b0e7545b624d8538824b03d40bd411f824a005c08f516b8d021dca8b4c397095d459e26091658e1217b28b1c4950e7945864499126a2bf0b1c1bb515d892a13028adc6670ed945662f0915790f622428aac78b0ed9454e33786e8a2a3036c049514f90b223328a6c551092a130a8a5c407217945262ae9147874e131a8a2c85310f2178437e84aea2870e5c89651278ca6449a8a0c495098d44fe2a9808d02e606b289ec6592277231c4468638a2730eb489bc493098944d607185b7038a3caa899c78f0ed91f363c787cca26322cc449863aa25f))) (q (ReplayFast.packedGroup 6 0x2a0c8858a7e97871d148bb91811a8a216432988cc977f2514683910b1a1524263c28365121225061a68929949a247618b8a289213100c1fa8909189e247410c8e1c923b1c544a0490986ca1e1420183f52656242410c8029123e24a447887450e2a04242588859119a194c48e49098e2a251463b9365148a141c3a28715021212c442c932f119902c63c380b126820d345218a4f14820c0c8bb40b187fe100c2a98d2121421c541fa80b1005208644848945189631e46328a4502122ede8bb8c5897672a049698d089213313c483cc8718d22924084917718b9241654492d31a2502c602b80b112030c441bb46398aa614e438383550eda09e4251916d080609b41fa928d21ee18e43c68b81170e2e0c8938681112623743b9871f0e522ea231cc40321ee0fd431c9341267e24049ae46398e264de498f83f5120a00a410c8bbf16f6231c77c888d120e251431c8bb70d022eca483cbc30eea2e9a482c9051212442c483527f912623743b948e5824600a493f88e4a1ef0fd43c4878526ea1d4c9a08b81267a00a410c8b7b26422df45c28b8316f2171c310872321ed4dd69b583f51702251447f937500514a362a985390e0e0d543b68279094645b4136878f0f0e1e2c5c0928d26824de65c3937796f628645bc9177031245f2946d36b08060fd44a2928d26eb08645be528d82464a34014537388f60ea41f6537189f23f6425a536f923a442e3a1910aa6a31c549a84d21815202146908028a6db2274448536b8e1e1c4c5d153698d0647128b0c1bf03c53486241893c927724ec3a28945116634748b08d20a6cb4d949b3c34d14854d96632871512894d8e43d91b0a2631d1489853618e8622649afc8b924794a3694688e4a6bb0864014535ba1ea492a9acd1570bc54d5e19089fea6ab2afc1908c76a6a732141908ac2a6a325143a28c7918ea442e893865322154d3e1a68a48927313e428384fb12714d3645c8736a697075c4d6534983ae26c29a3cb6f069228629a2c713170225145be5343862e0c8c1908960a6832ddc1a68a3ea67f2e6c5cf89378e222512471c8e3126d4cf647f834d11e1387e19f8e1ea67731dc99cc31717a54cd616486e09c3f0ffc99a8e1ea66f006400b828b016e05ea99ac0ad01560a2c011817aa66703d409153318a022712997c65318e924f61d584369277194c32a8d1c920709d40bb80bc91eb24ec49e890311ea24ac32a87452415388e62789418e8a25046254e1f858e471c0e4801d017938764878028928b1d144a0c655265d24de70a8e1d0b32387a47bc8f71282251449b81090d121594711532f8b8e44c2996c345069a28d2905c713069a0424905532b990a4ca618b8bd6a64f4c9c329865518e94c9e639865b19054c9616486baa6472e0432a8b7ca643141c27d8ba8a2771d1489d531f8e861d145e1531d970a2e045be8b87247a171c87a863a977f2efc5d8865317652efe32d8655177d1f762a587dca1bf110c86f507b841e41ea7efc1b71fbd4176079905ca57f116c95f517f8c2a45fa952c7272549017e066805ea09b09548264339868e0ce28c8c0d32321461e3949186891b114c24651c9887e472286cc1bd21b116fe22585be9e7b094c79e4ff385663fca469c0cd11a547a632a91e8a4eb150c93a5273857e49ca924c1bb02d548ee2a9923aa3ef1c6c92451d1889647428e1c2c12385474e0e291d2a27f1e248fb50f38cba43ca818c357227d23463c790308fef19c43fb48cf81a22342465c447119d232622188ca82af0144464402f82ae00ba895c55722554c2e2aa930aa5fb154497e52c188764b02947c561251d4c6e0e0813ea36319548d85017839a405a91ac653246946de30a91b6a34f0b348d3506183a241828c0c543230146ce2aa91b28a471e3429151258cd24492150c2c70541146e3c6851aa49b1e1c9264f4d8c823d32787c2c51e1d4c16982931301254c662078495262f0e14263531580d60fb288cc40f004e0e4488c8288a627006400d9311850a02ec207530f8eb61e0a986c5fb0f254c2e0b9853aa6131da4983c17306814c1605680af050a009c207530388c24c0616480bca5ff11942cf52fd82e64b2297dc107240d4be624a9246a5ef145426052f58a3e12548b852f38c32198c8c152f18046005c111419f81ae067a977c1f104914bb632d85e0a1bb437411852eb81961e4a7b9c2631ee54ba61be83c08f2743743c946e783de1b9a973c49b0b0613b2972c58322d94b8e1a2897ca5c3300c1a48a3ea5bf0d245204c238c42186c61151e9873246c20bfc17f23d239a26c6ce051b2a05246c652dd8aae130a96dc72d0e461ca46a74d8982ba362296cc0e701c616e296bc5cb0c154b561a0829d1e854b4e0849176a5a333a41cc8cb8a45b196c2f4922d0d9d4b3e2ce846aa59b00e479252cb83e60882964c4950a714b1e0e58124a58b1c2c80092c38bae00a23d0c71f0f421de2960c37f08260fda95fc64323993d260fb8f48a57b1e0c1ba52bb8cd617642028646a5730bac33982f2a56f038c0f181e905d60bcc950c55b06ba1e3c95052b5a56a312427e8c6ca56b13ec2808c528d6f07c412546b58d6a02ec35b517f8b8a46dc341917e9e3b1b2c78e4e079b1a054470352b389fe140c2828cd6926b19842f04929926a24ac2808928926b141c27e8934a4d717ec93551a3a346) (q (ReplayFast.packedGroup 6 0x43bc49cc89110f647a2058c895002a021c1aa83f50162308c2a78cfb1271445632b937492731c541369115126e24e40848c5d190e30fc63487430cc2487249cca6f1516296424887431271445663987150e8a316461d8a4518ca195c084921ca013195c88a40b1912a1c541368015010e0fd405889372012453c6aa8a891976344c3a18109073219842489378a29f13e45d9878f0a9e12142db5009926e1c5462e8a49190e30fc24881090e8619848f84f67a29e12d2058c895002a021c1fa80b118e61c5413687452702042462c8c6518762ede8c08657229d22561368015120a021c1aa83f517862254611852b26de4d148878b7d21de224442a8bb719f713e47b34bb796ea2de41cc9284912b2254058c54f016124e61cc866123dd22561fa8015010e09b45c28bc303171c4c5ba8b7d16f628645c09323073243bc28389451122225442a8845096a062c21349078aca487a482c38b08ae103a058c355184609b400a808707ea0cfc29c916d0e0e1c241c89107081e1e3c22b845b01621c543058e1d120a241c9b28507176e24e45228617148d24169c1890519c224dc6274bb38a0e13f467d894519f124165d98d55120a34b25d9c715128a32345d98d1e92731c5470e890726ca2edc80440b18f1e09b40588bc291eb0fac01e83f081632df45c38b8126ee24da043c3550aaa05cc29c83410e0e128c1c88279220e103c3c780af017202d404381e9035500561aa80b1260e0052472c45b0d7d238e22d82cf23291c360e48340802b02c400a835508060ffc1a0817902ee07ac029805926e510ae1aa88e283d708149e1401581620d541a0817707fe005448783552789005605883ff0aa60d541a081770e1a4f1c29a81671846239400a805500b24ccc4948077085623d427b81ea9253005400f82ad05ca088a0f5c93903d5238e21586db055907ae0f5852511c5239605883ff0aa60d541a081770e1a4f1c472817902ce308c2019019232a4f0c15681fd00ee0d849a9935512514f2e3a285c70caa4f2679885e2a6ab1d14905865526a94f1e1aa847f0f1e4f1c02a8057016624029e3d019232a0b3c37248e586aa02c41a0817908064f1c00f801503d623929e3c0b106aa0ffc1a08177278b40648ca82ad059e10ac37153c3a03200a404582ac8e1b0d542a983ff01620fd41b4878706ce441c38687830cfa465499e8919122627263a285c70caa27228cad019232a02f29e0c32313554efe0878028a77b48d487a938ca7771c3c898934f8b8617b299bd1790b3d4c5e014811b262d451e9a58a44a21f4d3c5c043b58aba0ed488750bba17616ea4a1c55d228d1e3624a855d0a724ef41ff8403266e05c40b689430aba0e9c94784c708fa045405e82730f194cde2ae84950a724ef499b9147a77603d48a353bd880612540b98179277200549ddc55d074e046c26353b982f209e424a855d00520ed49dbc045098d4ed61a28c02a7671d1438988ad22623d4c9c253b1868a303a9d7c025003604829d6c34518254eae00d8222a7530c8c4d353a7862e2f329d2c323136d4e8e19189b2a7430c8c4d8539f87524a3a9cec49d005143be32a90eea737308c63b5347847e1842996d32d268d4e66259939790b221fa9cac393070a17b299ac2bd26694e4e22d86dea7234e0c5c2538f821229229c6c61b24954e2e38484eca7130ea491c53878d06186c44253858dfe0c129c1c34d1499445689888ad0dfa44529c0c715128a29129bfd32b1701447e88f8190a6fb2164259537b8b8a185432d9200a6f3453c25953758b9244c2997c7270d061de23d7c0510f5d33b69978ceca6df14742765351869a292a997c68319c94c861a68a4ea5cf1a043448d2499cf1a043448ce692bf0424083895ea51b1a043448bbaa4a31d7436f51558052449e24f870aa21703cc1885009949a293c8048a46a1ef127c09c84f6a0131a244424f17a28a22e25dbc715069a04244a28bb718f1388e08481071295387e23d84369c3b4d047114d0ba482048a66fc0d32011331e32a8c6498471c5c8aa4bc3a6824cfa091c78f0b7902c609180b0977f0b1c928919e95070f3c9734a7f9846303a49fc5070969048e49f81229287007c059828a927f154c201817304f240c429c80f7127e0054090493f808a00a249dc08d06ba154c13a817304f240c48d981ab0a7203dc98d8f171a421e1c92081c300ae2402499c67f19d518f62e486890c7924be394867d0f7e1de430788db0776218426b40b19c3e02c409148f790b2230491e478d851602cc0144123858e048a31ccef926d1048e0f9828a8163154c29c84a30e121c1c247916d080609b41fa835504f21db431c871501621e3c3c4878d02464d044978c4e8247100c1fa812311ee00a410c9351069a29145278a4d1496290431084fd12131a0444248f78e2a4cf49b7892082472464014934f04321c546438c5d190631cc642865b09fa18849b040b184f209d41ff826d016224249928123069a29241fa8a43149e292c52087751f06449a091c0b112121c5420183f5024623dc497c93b043200a4497910b126524ee4a28cdf2216338a47bcced125a33c46698cc700521594394821911ae196c66e41238162242438a840307ea241c49d8219024600a402b80590c26250c47b893e9287194c88591310b92250a49dc715128a24ec5df8bc30212) (ReplayFast.packedGroup 6 0x24649b08317179a0c8455c820d18961dcc3ba86170cfa311c8b48c4c923313e495a84ed188d0b7e16f836526fe0d5400a80b1010e024416f836912520d9448c8a4d123a2862494c54f2146103c01080bd2032122c15690e50245246616f80b106aa1e1c1b2924d002a246438c91070a5b14b41a04919a7ba24649ae87450e264f741a688cd10b204249e6938f25a62ef248ccb8516f62df45ba8b7f0a0e0e6430b8f172495225630b924a85bf0b7c4948015010e0d54058910f0e260fd45c08c87123230fc63487430f1e153c70e83410e3205dc63986610732233444a885920324dc49bbc44f0b6d24a616f8355002a021c058809126aa24144948a4f149a28f45218e1d06821c1438c8177148a0ddc2e3839926ee4ecc27c84fd27bf13b452053778c4a185c4ff8a47125b08fc30749298e8a0d5400a808701621c4c9aa8905125a1e3c2a78e1d06821c640b3817726ee04241a6892927bb195c32a8c3aa6ef2e149bb84f909fa4f6e2768b78925b0b7c4968b7b18da08349ebc321157924a63ab920b0fc201dc0c682ad1252074c9eb53d98cae19545c653d78b7a113c80c53538e1a0dda16fc591125a0b7c99ec20d26a62e0216fc015010e1644496820d267a29349ab8a18812302b405d82df081e0ab400d8090a6ab14d479c533d8e8a02c44968713002a2414043933d18862e1432b8109069a1d5c466881310b24604630849b26aa12c43808304a67b083499e93d586420c8c4b1533d841a1c645c38a9f267a4f4e18d8b68a67b2dd432b850727a63ce446d853511764cf491e861f16fd4f4e5ba86570e3e3ce429a933d0ee64f3e3448b7e925b0054043892d18d2290c9e6d3cf0e8a1c4c5bd8c65279a30e29e8c16724154f3e32b8655193d24b600a8087125a32148878a490e262e046398c87187e042433087430732233442c893e925b0054043892d149a4d769ae87450e2631dc6218b85279b0d349e2c8b3277721f48f4535d8cae1954658492d8162005404383550a0e24b49dd8a45149e28f42e38399276618949ae89fea777141c3a2871306aa0fd49bb8109069a4e3c32a89c9119a19f419088590dc224fc1728399156d4e3e19189aca6ef2e1c5be8b750b8e0e649d98625153e4d7617282ad0dd2082c2448090925b141c0588015010e0d541fa8759068214d44969377271e29145278a3d0b8e0e649d9862526ba27fa9d9c93527273c3491e538f8cae195452a537786aa1d14389890502120d349bb8bb7177a195c466933910b24b4e1cc893e976f0d041a681090a6a141c3a287130e1649648b48bb725a6316461b865507323d9a9c1c85909694e063918c62a6ef0d541a08535171e1c2a9afc31717b92ede1a681090e8a1c4c6228bb718c524b6496890506aa0fd45c38b7d26462dd41cc933d16d20c6c54f935d85ca0ab403b9345a3d248dc213533d8e1649648b48b7926ee4ca62b288c4a2d313dc1878610925b141c4964b8f83ea14aa496cb8716fa4c8c5ba8b7f0732185c8a2935e8f7f2e345c7863d8d122722295c3930bb902c61368015010e0d541fa80b10c7a493429587bf189e4d048b48715189a445461a47bf86ca4dfc13683f50f7e2e1452693290cae310a3dfc92d14324cf43df492d86ca09b41fa892d2652195c5dec317179524b61b287bf05ca248e5b4831b153d1efe3c38279177a103c010802526b918f60588279002a021c3df863d125a313c13c93450f7e09b4491802526f3103c9bac44f272524b600a827901621efc31e826d010e1d745e1921d124624b49ae4923a6820fd48b4871507ea248c88a8c4c9247248c9ae5169a6d62e2488a8b9c8f7f1e2c9a2829d0f7d18f631e8c85016218f48b48b80a6bb48c42f6839326b945a6190820d158518f6058801522d218f29a2d21d004a0a745de840ea2d309b404383f522d2195c9949333a666293299ec2e526ad4cce191894aa6530d3408493b2a2d345a4621521d8b9617b410c8385016a103a8b4c20d06422ada5d5d395081d18f61fa8015120a09b405887191c3a45a45d58087170e09e413a826d120a18f4012840f01720ddc87b9376a2d300545ba4e1d8f1e153c8834bbd889e116c372463da67a2e1c5c28b7b0a0e18f470e8b7e8c7b0fd431e88911176492c30f820d153d2eae32b8713222a44ec33e92d70e8a1c4c466885922621bf45de8bab0a0e45a49dd4e1d8b9648c42f64bc3894605e429c4a6f89f213f44a08a6e975f113c2074941893613b23dfc6e90dc2113c3df48958cc22334422842308c61ba2058c26d002a021c1aa83f5016249341b2852b112a25049268895175e24dc5e18c849023204440988590eae1be42594bc3926e4ca25d7d24d112a31cc38a9345187522565e18b85112a1d4c8878b7d16fe43bc30b889110f649141cc8b74912b1c4c44a8937170114ae3c3871718461e0c295925e912b2e345d89115175d02c61368015010e0fd444a87151c3a22541368015010e0fd490e80b1093622541368015120a021c1fa933326aa4dbe49b8c3f073219849c78715096a21644668743190d4cce058849b112a09b400a8905010e0fd4999935589f213b29a2d11518e140263a29008a66730ec63987150e8a195c89888cd0dfa21642588109270102c644a871504da005404383f51c3a22541368015010e0fd4058921da21e0d345228a3d229f)))) (q (q (ReplayFast.packedGroup 6 0x482a408c0150a5a09d448283f5165a3c1c084834d0e2624141fa8a5124ba01e437d8d411a7e1d0c3c588cd108a21642138425072e118c39c83eb1a0a13e424884b08df71c4c1cc8811084e0c1442186fb1165497665d87171a16103c597c39124b929467838713165e2d445b083990e86233442c84b5096613e4247849114a12cb6783834d0e262cb461f8079190e1d0c4668845084e0e646394b478ed645b2596cf0702120d343898b2f16a22d841cc8743119a216425a84b309f213f42478a5189da2d1a13ac71307ea4c7c5c88af90cca0d3c96982748a5b021c482801514a214b49ca8b2d081d4cfe3a28b33198232e432c8b359166224c95a4b2d889e116c96b834d0e8a1c4c59686591166224c59a80792416059c36f8bb78ebe0d0259ac3f5188a4ad461e4b2d869a1d1438983f5164a2c4c32b88b311264ad422d92d7163914b65288087002a24145db852d165a1c4c3a2834d1a42233442c88450eae1f8408483f5166a4cfc03c8423241610940c8816708c6074c29c85bd091e0e44258840f0b3a342c68f533f8e261d1469088b31126233442c8757102624141fa9305256a4cfc4e483050cfa1c0436f84b1089e13e42078f210726182c65c533f8e7632c2982c73b19812cd63af878b0682059c905807918852cb61a693050e2634841fa8b2d08461cec5aa44238e26108a596c7451a4222cc449890507ea2cac59a89c9256a19f459693358c161b7c1c98baea60b1e2c5914bb78a5a3484982834d02121c4c3a287571026233442c9311108a1f841fa8bb7187601e490584250322059c23181d30a7245b42de848f09624c4e27e850719f14c4638993cb060a1c0439a84b0976f1c4c3a2834d062e22cc44983f50eb21d7c3c7834102ce482c03c8c45256a30f461c8bb71795108e1cc8422a60b1c4c3a2834d1a4222b443d8b1323d22c6a690c6551a41294600a8a5122d21d143898aef069e4b4e3ab88cd0ffe21141a783f516ea01e42138425072e118c2f692592443488437152b58b921a2431a51698cb2195c578452d8ed614b2211c745119a2724422867d1eb6108a8a7c78b0dbd44f607382ea991f484436f4a51802a29425d9c4850dbd2e567c186348f7f1c4c5788b95069e1efc4e4867d0c1529469ec88e396fa2dd416f8421869e2bba16fc74503171c4c9e24087802a0fd413688e3010e062c2a08bb305be24042108a669203238c9828f49120110863a88755141e294453190ef1122225c43d87ff2362108414c42df8ea21d540be854d191e0b7c5938c9121de225c3ff829505a2234289dc53919b71c1c3b64bb3802a062c98288e30a823d240588901a2320d5c0b991b3035602ec05c931b1201062e00a88e3010e062c5d98cdb189e09b41fa8c4b126e0d2c58a4cdb802a238c9899305229e28725d9c18b002a238c043826d22761c541a68bb30e2a3d24136890507ea336a89dc3f5002a09b44718087031644ea5d9cb3f19e232547838bb299b71d141a6893719222cec88a913d19b619f4308513b95e60d3c99f4f079e0e198c3308b2e9e0f2d443328cac9a43196432b8b2a92572be41a7827483171c4c00a88e3010e4c147a4826d120a0fd4690818b1256310c6428b850cae3c1a495c18b002a1c4c471808726264c147a4826d120a0fd48b4913b163e321c61f8a4918e60d2c33287430aaa0d5c0b981ad073223344958101270544ee38993dd1e0f44ec1a1834b16262c6c7838a0ca2772514898913b0b86172433e861318e145a650c914f8aaa0d5c0b99009824206b2783c39921de15540b981ad112214e40808855091e12ca0c5c0151a42238c043826d07ea062c6218c85229e31da690c78b1a16103c01393350509342e3c5937492771d5c03c87e10321062e00a88e3010e09b41fa818b0e2624c41a6893b163e321c61f866517671d0c03c8a619e120a6249dc109069a05f438983f50e8a25149ee9365163630ec2a7807920124f44495493195de2e045be834f128924ae27c871307ea14e48b683911766103c3c7937684eb1c4c13a418b82fa1644283818b069a4dbc9c748e380460094988427595f22ec45c88665073201e44668845084d021e9899395081e07cc05a401586aa00542a0808704ea1e1c1b491070e0e14e43c1833f02e6238c487854b11e109d604383ff002a0d5413a834102ee05cc9e3892b1207240c624492b8a86152c9e38a4284eb021c1ff8403002a24ec53082751207151c51f427594c2021c00a85411786100c13c8d2107fe09d41aa8c231262335c23f8d0a84eb298404380150a820d545e1840304f234841ff874b0e9e09d43c78f070a72243c481427584f209d413683ff08062f0c1fa8cd912562e64669871f017a00a4481853906c6123c5f4821905ee333c2e3936d21dd298600a854b0a86021c2a083551786100c13c8d2107fe24ec521878f1e0e14e4478890294a7294c6478a510a8a2982647c5470a9a323a529c5490a86152c5294087810e005478bc0b112512ef6535854d193124a661a854d147d0b7e64a854d14cd02c62a4854b147900561aa80b1002a14b4611409181220dda00ac2df002a0d9448ccc53274e2dda00ac2df189e005404382df01624d045bb8c530e2a1d149aa890507ea315461a8657118e3be448c8e1d0e0a1c6462589c90cfa1a243058c4c9233315438f87151892) (q (ReplayFast.packedGroup 6 0x308c19e8539091e1d144e48b1b18e2489c5e94cfb869a152c38989c926752cf63c3878295eb2e04210854b0e261e1c1fa87830cfa27245be492f8caa196457a489796d20c744be401f802a007c44b8423147d225e043855317860054058801f010e154c00a892f16ee0d3458a8c4b112e313a31ecb3b0c7a2cf2497c015010e007c62a8cfb069a24bc2a38c48925f2c54627855307ea1c543a18659116621f43ab87ff0cb21c5423d8c4b139246c433e8397125e1b8a67dcb77003f0054043801f0aa62f0c05847a58f4a1ba24a9cfe90dd102c62a980b108470d5c0b98f4281630ea423d84370f324dcc02c8719075210dc2f68709008242fa00fc0b1010e154c00a801f08461e3c8048953143228341a58a49112f198c3c7847f07ea171c44b4bbf816e078a5dbc71323dd24c63898bb71199108e00f80b1010e154c00a895308463d6c80489308847154c4a9871307ea108c1ab852d184609b46368b23170a150c1a589448847154c4a9871307ea2864506834b149a1e2c52185430845254e5228357273524c63898a751516284c544910f0a861d0c331878b19f61d5c1cb87ff08f61fdc497c43705a2238e03b829a803f02c40438553002a24bc00f88e30f1e402452448e398e629248d98b1f190e3174634834b0cc62efa00fc92f0162021c2a98015003e1e3c8048a45229e1e3c23f83f50b8e195450688978ff221dc44688e30c69007e49780b1010e154c5e183ff002a0fd488c895306ae05cc8d9852d0a7209b424790ef11220b1c42a82850032007c4989241035606a403b8101112e1d541a58f710961225e87788970ffe195449b854305322c624a9d11912a6453e1a58a0c92a70ffc8a7850b0a0e254a8a7d14f123945a62a18a42a29f195438983f51486293c478854326c22724312867d06c627fc23d86e306c244ee17480bca23329148d98c791636319462c834b0cb22efe2a19328925f2e0405880870aa60ffc00a892f08fe1e3c0918bbf143124be5be86550aa60ffc1fa873114322e1c5bd8173236614b4283853916f209b47a4931d091e1c242b28617125e18345bf4bbf8a5a077c47f8bbea0130d5c0b9913a8ff3171c32a91b1072e10dc36f86e900ee19f416886350ff20a6a7fdc0d90dc524c604190088163021c00a80b112624e847ad873b19093d6e3c58c849a170c7c4b94bb790b24bea498c015010e02c41a6854b0e260fd44988bb71a161cec63b4e1f88fe16f25dbc94504da2edc1a687130a96108a5dbc745069a1c4c2a58655115a21ec2a98bb702ce482c8d88077072e387a685c78b18ed24c600a808701621d14084834d0a961c4c9c78655102722b47a98855262102c65c080b11262204a5e0c47f0b6d2e9e23f86de9263152c38983ff07ea1e2c2108b6911fe2df44988b85139209b433e8bb7063605dc54f847b0dc62e8e17482e101792e461e784ec816302c4409c81316f92be69e78b869027152c1fa84210e26108e4e4867d04eb11ec36f40b1a63e152c38983ff07ea1e3c3c58421170e23fc9918b7d170a2dec38f88ad1392141c45d868906c645d45bf8361153e02f411f806b05d209aa043c0870f0e2044058827506ca2f3418b8f4518a509d6043878710222ddc058c015010e09d4058881314920fd413a87871a4229145068a3d069615242114813943209d62aa852d21464462058c087002a02c413a88129253109c91b85e690273c1c084834d0a960fd461f8b1f18e61bee03c86fa84eb005404380b106ca0fd413a881291c719f436f48419ea60c12409c34d0a961c4c3c38813139219f43c148139e8a31da13acd210e8a04241a6854b0e261d5c466881310b24c4499c40b1a49a1e1c1fa80b10a962e4457c8f0717622ee41cc80790b8a109c420887b10aa24d430b8bc11ff61ce427c9285174d02c6690854b11c5021e13a8087016214b44944811a72a4de2058c52d016109d6043852d04ea28fc13a8c4f04ea241400a83f50e8a20449ca840f089e116c96b914f18aa2e8c38a834d1a1619644598893256a3132685c745164e2cf432b8b3497471d145799169173a4dac1a78b34902309d400a83f5120a20445d1871526ca1c541a683f51a421d144598893256a3d6c46688450eae1ffc62589c90cfa342c03c842526aa0a6a685c905192632643058d0b24ad3d6e48283f516762d0459e89c90f1619f499a4ba39a421d145798b8917362e8c1a780790e2227243c588cd0cfa21147ad8424902334844088b15260f1d14387834d119a21143ab87ff186a01e421284631896272414d867d260d2c0618b8b00a6cb1d14690834d119a21143ab87ff19362d0c671807913924d76212829b0cfa4d56231930785a21b8a408c70f1a421d145798b89174a2e6c1a780791392233433e8689108a2e742138425072e118c371861107da0afc13380df05d509d6043852d04ea20445244a6f873229bc5448cfb8e262334456885910f6179c37e8cfb095d29be3a18713119a22b442c887b0bce1bf453784ae90230054043852d04ea28644828811272a103c22d92d70e8a1c4c1fa8a0d069619644598893149e4b4e95a8a4690230054043852d04ea2864296881124bb1d141a58a3d03162912408c52d1419062e32b818a8a5b0d5c9834275810e0054296827510224e542078c870e862c7c9ba8bb7187e059c596c66500f2) (ReplayFast.packedGroup 6 0x10ac5c2871518ee293448f834d20320a4c4e442e781220ffc2018673002a15441aa84950a7205dc5e192fd05ce244c48a854711e24ee437a49158ce61c6c70e835502ee24449dc93c303fa4f5a489c71b0ce6387450c854716f50b9e04883ff080619cc00a855106aa125429c817717864bf43c68a1f05ce23c437ad3c303fa4d5a173c6730e3610ac8838355069a1bd4387878707ea272433e89130d121b8c1739019202a0164308891492270d54339892126be0d848ca46f58ce6244c9e181fd0de9287e1ff84030ce60d5447f93c3232a07f454f836127a5024633980150aa21c6c88387871c3a2f0c97e83f5143e1c540488b01191a31dc526834d13921a2448e8c7e96032c0452e854514f12c062a68547194d247624a871b23321c2c20785d715ea02d2048ca1f002a1c6c3398e1d25fa2c045b5801525fa154499c84950a7205dc48e83f506aa19cc38d91070f0e0d3449b826d01212cee59d85450a8e2952580c71b0ce6387497e8b0116d72d0c61c854d14852d0e2a2854714792c061fa92fd0ce6154438d91070f0e24145a187151c3a2f0c24a8b6b16da24449b389c90d122c046334b6da5fa15445e1867307ea1c6c8838787120a2d0c5b5849516da23c45c78a511602291a5c7c4f90a024f7a5b6d2fd0aa22f0c5b5871f27ba1c5448284950a72059c3a283f5069a22b446688c7139222ec3ef8ef90cfa1a24462877516da45d45c78611047e0c3c27b8aba971f2e3c8fb8c5a96db13e42cb914d020206325b5d3dd0e2a1c6c24a874507ea244c522834d118e223495a8b0118e12d0e38a8c452642293c63c854d139219f49e586170c4a32049a38ac89677327c2a68a70943f2cec5c24a1b94362e2c2a68a1e943715142a38a1a9677005438d86731c3a15448838787170e24145e1849507ea23fc5be8b7b167629445808b7e967713e428093da9603466438585d700522bd62a8849500924eda545c66f272929be34492b51f064712528c655256a185c9ad4a23a56a3e0c4724a1d8cc6226250bd2451307486443f4421884228624a2c34d229d24e62b08f6c92570c5c5ea490f8cc62c7a480c66107322eda472c6890e4e1de244ec3992289210e1a593ca90270c0478846fb8cb22c6a37ac321157d0cf6082898681631e94472401f8ab22f0200ac0150eb61d84338818b0162313c00a86730ce20cf4058801f147d0a4e33e86e2803f007c149834d0e8a1c5400a80b10cde1d6c32883f50dea204c37d86711869204e339875b0e762d0237ac73b19c1007e14980b1002a0d343a287150ce219bc339865107ea1bd400f8c350df7153403c88b31392069c421935c8c7b1214371401f8ca219cc33786710dea0d3438a83f516862c9c2a689c90c7a19f400f8b008deb0fd46488b3b0a9a4c1a149c0150ce619c419e80b115e64c7c5c48a1d174a0d3c2a680790cde2e6c3888b9f0ce22e24482865107ea22cc4e488430cfa1a242138425173a0e5c23186e30c22007c1f680df24e502c600a867101621d6c3b0818a810f1d14043418ba1461e0c207925907221c2a058c0150ce2241433786730ca20fd419e80b103162a2c53e8a23142629643a1834b0a9229ba0c5c6710cde19cc3b3875b0ca2152c389818b052604241a686f50df632f43a188b3119a22b443e88591ea60c1437f87010bc612c427c87351e4232ea37dc34d0212152c37d46f5869a04242a58a508527152c98f892a8317152c3898cad1a822ec45a880790e8604241a6920b116623340b388430fbe21648b684250322341423181d32302048c68d40b1802a19bc3398671067a1bd41498549016249740c546f5852602c40c580150ed2194403c854906961d1438988b32416069c0b3834104da0a62149c0150ce619c419e82930ce228f2149c0b103160054338866f0ed21d9c3ad865107ea0a4c61d81090a960d2c3a28713128a2334456826d0fbe21647a9834126220c140b387010dea063425881d309f23c842dd88d70b2e329a149c6710cde1d6c3288cb30212152c1a587450e26204c982418b802a19cc338833d03160a4a3dfd38310fd0a4e00a86731419062e3df80150526062c05847bf802a19cc3388b1285270054339866f1635062e328834d0a920b7a058c745002a19bc3ad865107ea227405887bf120215241cc818b127243bc1499344920319c45ba47bf8f7e1cec5da47bf863a260a058c89d0e8a00543398671067a19bc05887bf16d62db450b8549121d1efe44e8745002a19cc338833d12021efc2a48a19121f0d3c0c547bf8ce22414337867307ea286c2a587bf24b2007a480c66f16f9227600a867315dd1fe62b28778867b1d9c4809308816300541fa86710cde1d6c3288b7516fa2e1c5bf83990b8e4ad4448887b126a185c39d8b84810f15240c5401f8ce22414339860b0c220e4c121823f081e02bc22782eb0dc5005600a80870aa62f0c05880870aa6007c3c3836920120cf49a08b3d0d4a19f41ff801507ea312c6278b15121e401c32c85c70c6a455c3fc433d810e154c5e180150162021c2a9801f0f0e402400a833d1492154c59e867d0f0e40241b283f514321d14389924d148a19542e38635112221ec5068a4714520d2c39782f7139246c4253889c867b007c043801515ea0fd419e878706ca1cec995433d869a152c3898553167a19f41b2924d19f6))) (q (ReplayFast.packedGroup 6 0xd02983c549194934a633f8d28a60b147439f52f78f161ce2969c3a908592e262a28543171149ce340872b0ef1497644c88d90ef1495e3a187451aa948de22c840ea44f151461a522188c6158c2cf521d8d4611dc36f5219879e0fc2905c3cf0c1d2cfe90586650cae2cfa905cc950cb22c9a06bc1a9035a035c04951ef8de62eda8d0c7190b961c2a82ac583236524ae4958b8497db1c943908bec89df4154277431397b60c4c563519588a60ffc216517588b2163a49fc543127d453e2e4867f0c6d446e307860b047a1aea88cc3cb0c21443e5bd850d0a022602883c3571eda070c0d44bbb8c4e187c5dd50ef8d021e8285fc075234140268048315063e2a9a804c9890626258a7f4c7250e462f3a7eac5010a1a26a27b6c1a9035a035c0f44f5b92222f6c18a89b49e832f4418a89aa9c3b0e142074b658926157c97b4a8b951619643298b649ba7124c97b4d5386962c9269ec68923892d465a886590ca62d8a68dcd1b0cae19645994d1b96be199465d4b078cb2194c5834d058aca140499b929299f708fc2e5860c9783148439f4bb58d06186c3664bb198da0c5c5e84bab875a109a5cfc67527112e7633a83b30bd92e3e2b285010f412db6796821c80ef01dc14b442588ca01e42124b618f320fb25aecc830cbe2c7a5a8cd510cbe2d7a545cd530cbe2d82408c5651edd1e360eb921e85cf1e143c1418b8316197c32d8b50831734f43318b5c81231c8437a4021827a13da00ac0150aa202443c784950a7205dc5e192fd004219c423f812303c6038c3744091802a1c6c2a8878d0f1624745b6818b25fa02441fa881117021c548878551092a14e40b38f0705ce2a2c5244b6d8f1a4be400a4a8b8a8e1c546438743119a1f7c545810313612a2e2a3934903191e360488b8101221e341b2932a923b19cc88348118cde20423c6c091002a4bf4887878d151632144828551092a2f0c97e8c69123a13e428084ed18b924765248c690e2a151c6398c3f190e19849b08617123a31ea173cd2f194629d45a6874305cd2a2e1d68b6d120a2a2c207845b07da3cfc3714b6d8cde113c5d54b3594fa198c5094a1f86962c72149c34b0525024600a8a1f012129be0958dd2943f1e2c2908f2092870afc370492b86962c8a490c5d70e1524567a0834092230c5c191898891f3178c478cf0d0e6d210633e861104ce1b8a37ac70f1fa90c861f68799086d0b9e2a682e6852722b40f5cf5310f60c1414985e6833b0e5c2634091802a12542a8853902ee2f0c97e80910642067448a8b850dea2934337871b220e1e1c490871507ea0d340f58c428deb1c54482866f07ea4e544088945081e1e1c22d92d7267e07ae32b86f518fd06761908b85002a12542a8853907fe100c19080911786067448f81ea833b06741fa85510766125426392fd128a1c540808427164631fc32c85c90dea2cf41b2867d17b618d417b884111211bd63a28b351919067624a855125fa14e41ff84030cde2f0c38d819d1c3a07ac488854711f1067624a85510766131c33792fd033a10ae2158c6c8643005419086f5002a12542a8853902ee2f0c97e88f083d719bc0bb8355277207aa3c6c6f500290c8600a83210deb12542a892fd0f1a14e20cec47f0246067479144278cde48e2190c70f012219bc00a92fd0e8a0fd44828321084e286437a9395102225142078787118e116c527888d25ae4b4a37ac01525fa12542a88bc30a7205dc0108a43084e2414337871b07ea441c4908787148e293c51185651482145427644278cae28f2190c0150aa22f0c48280910cde0fd421386f506424e54408840f0f0e113c22d92d7069a1c3c3a288b3034e231c44693a5256a30f458e807924410c861a6866f0aa21c6c1fa910712421e1c3a2870f118e22349d292b50642083456046f58cae0c8c4d24427802a12542a892fd178614e438780910cde059c38d83f50dea109c1a184210eda1e1c5c3892114de2dfa490c66f1241109e33787450e360fd446688c70fbe21144468427220e1e1c5c392b516fe2486102921c8deb195c5ba4091802a12542a8853902ee2f0c97e86f501221e3448ac0211601024600a92fd092a154429c878d002a4bf437a8a4d002a12542a892fd178624542e3865501221bd41fa8c43164601e44948397098e2bd408d491598ee1bd600a84950aa214e40bb8bc325fa1bd43c684950aa223c60108b6a8deb005424a85510a724bf43c686f4912b195432c8a108df7195437d46f5802a4bf404886f5128a1c3c24a85510e8a348447888ad10f629148d88895223523c604886f507ea00543a284950aa214e40b392fd128a34845e188f1112a13048a680470235225638788ad117612542a8853902ee2f0c27c8895122a49341b2892a922b1c3c45688bb09f2225428a813f274a1c7c8ba8317064626244d78963122708fc18848f18e1e30ec58d82e7919a01e43ef884505cd1bd637a801525fa286237ac091002a4bf424a85510a721bd43c6c671074e250c23d84c7007e10da37ac92f08421c3c0b3874507ea23343ef8845084f2dd42138aee80431bd420780270042006c98b46f5815e113c0f18122884f01e4173c427031e0a4e1cb8101098d024600a92fd05ce0244149842b8a8e2932149c71b0ce63874636409185ce02441ff8673002a154438d84950a7205dc97e83f50f1a) (q (ReplayFast.packedGroup 6 0x118c1f6549b8c1250aaa4cc22328db0884a2fc35906114c869908b86a2ff1c9c8bf5191856a46427f9c30d1fe550962aa945ea823199ca1253ff811a50429fcc65527f14de62aa93fea09719549bc49458aba412a210c9450841491632a9244a47719ac91d50f38a8a43ca9a1c54f28d94c6e2aa9342a53b0d4c1844c318e8630c28aec55122b94836079931aa1f7155c87d4dab804e36aa865c07524193e960268fa48863013494e442f88621d9c217405f8296017c79a88bd0022000c8654d7f80e235faa4bc03b1ec928763888a1ca92b167c8bc8f2ea69f1e242a7934ea9271c8c2828736a92317b41009230a91f0d643b6548d81ca3f3a881c6a32205522e1ff8536a9130b0c8df534f8ae616f24a9c9530dbd3c46456885509622edc1808397269e3c423e2c7c52479521e05680af0d75521609c9298a90704e4188548184ca0c421e9c3d30d3e182aa3fc2e10d421b8a9efc2690dc5431e170869b0dc5035606a8092874b173c1d285ec97632ec45bd4f5b8aaa431a44bd3df1eb6225aa3ec23b06e94ff638f93fca8f707441ba50c7a81e14f486381cb017951e607b81ac8243011c09052dba88200a2688d2db1a21507654f941ca8ef15947f85475a66a51ce5539471863a258a99ac325266951be0e1915e852b09bc14a546d8ade45b2a35c357226530c63a387451861509634a864897531dd45d44ca78ebe06ba64ccca719ae151464c4ca78a8615246534cd9a85e1b8a654d42519b2152465454698ebe1b82a33cb150a862c62a32d04f0a76518e229858ea8c3158c8b652278a86489aa2fc35b021a05c40d6534382e24d0aa2ec49b0e15516605d9458a8b70af41618648838f071c09f4fe5816e3f92a2cc0af05d5381e703815b02923652a2bc1c701f204f2871c02321c551561c28028a8a704bc0048874a8a301540e680fb273a0512a27c311289b073409f533f8e321c2c38c9127267d4dae38a936aa7fb4b6c9fe543786b650daa25c2cb048d2a7e9ea897d064a2a7a8bad1750a79512616786bea88f173433791250c9a07cca1a5445880610b2a20c555094605c4a209443a46e14f2a20c555281e14e42078171016950fe0b68538a86f50dc78c543da1420c42a1dc311287303ec3855437821a0c22a1ac64d0d360a0aa19c10d005150c626e870aa85f02b405786bea85b126ca07542b859a091aa14c563281d509e5eb868917a92be657c8b80a84b150c2a28c9aa803500ca0054238abe3bd4014810f098544ce2ad9132a843023490a541f936e32341918b86a83b2e14563831f13690c665ed8ac7063226d2a0dc16d0a79369609d84f69b473694130825d04ae368aa0cc0f70e15505e05780b903d1444e2b09112a82b07142c75413863e26daa08c5612181503e2aa8536a81b07a40d25343894614e2688c7211a210c4e49183131709248e9a18922a807500c27e94030a1626a2a05c4a1081d502662784fd18b9501e22e83f0a80b14144e74f7199e627ec27f8d14966f3dc459b850512e9500e6238505134d2d2e5a08b4b09fe25eaa00cc5318c213fc4da509f89e6427c2765381a47a4e0439b4d178e3e1c8c68b49119222225a9ffc1730a794ff63938d0ea7f702b40558376a7f3171c31a4c8f8e3e236464753f7879e14641f7513ba49a1a74242857d0dc60d9c89d53f58e861d1467853d18a324f429f9c5190f9946ce2b791b2a7e31ca44318778a41323643b951059f1646da67cc7890ab644143c144818c2a19fc9044471890211c405e49e193c2141467c49d78a02275a7b0c1f31ec14fbe9c78b7c93af14344eb53eda62633162808cc485271c4414953eb8e164b0e2ea92c2a09719c41d3904a8473175c11c860ea7d3248401453e7864a26aa9f2c9d5198614144e353e38a1625a29f0c50513d1218e43184d8a7731a049dc53df9eb62e129eec65527294ece32a93b2a25f145489753db83fe083c01453d9847e17541e5860ea6bf4d7c5c353d786ee0b3c1658610a7a7189457542758ce209d29e8c3cf07d54f3e3388436a79b0e643df91e8a79712748cc4b5f8cc619545af527388f61b8a7c1c68124e63e0c31b53c797a64f1618e89aca7870c744d553b98c4248229d3c671274d4d663c3869d249a1b8484a86dea413198c38893cb26b2229443c9208a76f034c36482b51f914ece3129394a74f1a7413a539b85d2122437153958e6e3c3490449d58a1613f44ea53898ce2499290dc86109b1425e3c390969147486c45152e7879e1842699c319157934a69738d291a654e0e2b188d6a2f745ec7974fbd8d02188c3bc8fbd24114dfe022903ea6b3171c367828f26b24de20c5c18b0ca6196432a8b529aa7354c5c3527fa4fe4de62e38636a6eb0d2c58d51d9a3b224529b8c55502e6448429e81d122e94dbe2a18c4aa6db1d147989244a6cf4d6c1f551ff9166171c8ff500d88de40329b2c059205d481625993972489441e2af817324093c1e0b9910690871c444214d219a423c1a9aec6e91e7e0fb29adc38d07a94d5e38893ca942f0e6450b5355835206ac01f8120a69312449155345815e163a9a0c6530cb22c8299fc49d1e314ce618d8afea66f0c944d2533586362622995c2d315710dce1fa8372a653142c4d54147828e1682991c49d0e154c7642a9310a62f0fd41cb842ca62312c40808308a6131594997515fa2be) (ReplayFast.packedGroup 6 0x3f2e26d870a9c67182416686b6965b25cc4d2897d1356252c4d38b4316592bce5798d9f02a238ca579c1652505283e0648fca92f7314c5268109170925de4bb897a94170cf44e94971827613c24a4c94912e2283c0838a0a92e3040c0828af2929325d44a4810912e150fe2aa943eab770d2c1a28b0aab73158421652e3a5c6266a70dd5b91c36106c6e455b9883e104c6e34fb9819a3ee4a7f55b786fa464aad9c45f2b6556d638c871d03e2088aad9d49b0c12009c1ea55b1a5a234e2967c43d259d56be2be90a2909301241dc43f9882653fc319884910720fe2a7fc41329fd538e0e480fea8b71a54a714a279f5210c400883bc92bf072479c433d92be0cf4513528192c62af40eb89fe9c0b199ca2d869b0dc1362e70292811b1556b62a5854d1925567e2e5869d2b3e182aad5c3d70bd95676ace826a9e230ea4ac545a588ca1692572c4911e2112c624884fd096105fe0bf8ae4ab53147c3e65165875a459489555a78ab64162ad2c3ad1ba5568e1cb8dd2ab431e1c13a559f8f0e109c33783d70dbd567610482f093931c444e44f158cf23c52acdc6670d7d566611f826a9bc7147c39e4ae39bc62b8aacbc75f0e7556562c795938a9e14f20edc18103b556467e083beaaa7174caa9558f893614faac6c47b0ed61d7c3b483a9086e3e9c3fb558b8cea17b2611c673184556263a286570a9a2262ac3c02509424384a92d5250a6d29e6478924494d729ac2a18a78ab0b151c2a18a62ab0710dc219839707ea4562ac0c3ff0ae214daabfc34f0a8e2262abec7670dbd55ee31089b2aaf316640db81dcaaef14642b785b69e1b3c348db492d8e0a1d861e7892c8eb31d643b086e8aaeb3e3c098557385ca1fda7c5cf8b0bc148062e29200a6db19549b65571a2063fe2ab7c58b214555b605c87590ec2114c795556b99a214344e549e38a0e142c4f146a58d4a1b82ab4c2e1047609aa89ac7630eb21d8489a5567a9121b7a89ac48511a244d43e6556589121ba27bdc0d31ef5558e33685d30c910a0613e8281044155863538648a15f1c6c1ae90aeaabf0db409f555da83200a2aadc71b06220734a1d91f7027d556687092c7a58e14da14ac3470529555e8a2934caaab09e479c55538d4e182aaa8c03f0129553e2ae83b3098152262309488aa9b101c985554b8cde1b7aaa4c6a70c192ee658e8c7b04de302a5b8c51f07712bde57b8b7104de2ee26c8c1b903663642aa3c7670ed206aaaa2c71b0aa21db2431c4910e521dd42b284fb10c553863b3876b055903562af94e0806f00dc06a429f853e0bb2aa1d20f0aae144caa0c047098154fe17d8334aa7b1184a97553b8e261c544bf54118ba65042a9cc0f501ee14e2a9bc55f098d1dc630a86830e4e1dc2853c47f214d54d638e870aaa673a8c0ac8e20a61b343c4f984ff19d139be20183949c2717d4a894e0f80e601c47374e0d847253d40144e0b88964c32704c55d099134de2db80e50b752bb6389854b11312b9e310936c95c72b8c6e24ae195c236f2572cdcb1c1a060470a4ae39c2606047054ae19c1206047074adf95be54cc5718aed0c2a2b9a56fcd3715ca2b8430d8ade95cb185c3108ae49a6f187c31286271a6d2db601d8b6caa6754cc6a1861d1a7154ce30c86231a9954c612f8ff6aa5f0b3c35d4d95829a057c0b18d94a3bb4774141552d83920cfc85b552ba3ba3d2aa94c38108860efa96ec51f25b938762278e1caa4f0fd429b5525839605eaa91c1cf02854a060ac81d31c0a4a027bdc2b51ef64642a90c1b5029a409c096551f85620b6aa8ec3e507ce170210ec03b0446087433b85eca16b037485a551ba98a00eca8cc0ad1f29545e7b681c10351071e07c81c6aa2b115c1c583d4aa2743a41df9511801a004c7d0550f8aca54364d481d71481542e63789b703ae293aa5cc6692971542636692c127f1541e20390e0aa0b153c2b98538aa0703cc0a053778ae24ddc29b550197960c5c5ba50418092410411254ff887611a2a7ec547243d53eea3f836ea9f30f7c13554f78aae12143c790fca9eb17541e8860e91ef124427e88f7096153ce310865b29e31c448f586f10dde4f22a77c117231d53b6a2b84f6a9d71c843448778a9d31c2429c853d072648da5a7c5830f052d2e08b914c92ef2d2c4bb850712e925ee5a08b4f0a1225ea5a5c50d0a162ce259bcb371695539e38e9198a9cb157421b54e38ba61832a70cef50981537e3b584c2a9bb471444388dca9b7103429b54d9a9424da2a6bc34911311e6e2e486810e3e1e6c8b554d58b8e21f42f154d380925152a68c86f11b2167c3628778a99f160ca1651ff8e2247faa66c74703ae0d248d152eb85664baaa65c1bf01ca3eb2a64c1bf02f540ce0699032a98f034c16b8469109e2022a62c265298707c412250a5861a4292848c43d09a2424281ac0e100a6074481a42c5858a02f2a60c44307020ef2a5fc287050607ec32354bd837204ba83fc1bd20fd52ee3219324a973173432454b78d2e1b82964c551259152d64758315121552ce0658060a9631ea47f7422b84561802783c5551e0d4bfe2a292fe866f0be41a28336a95f124426b54ad89b205342d054ab875a4a22798cf31126952a62b187c4904f1d1c17c8826a3eb47d439b54a789aa017aa52c8792305528e4299284a9432364a4fc879236d43e633690f8a93b))))) (q (q (q (ReplayFast.packedGroup 6 0x3742b10c0cf1b76093c0698dc9013202fc02987eb046636fc1868db7248242342288dd12bde371293ec009001649f266fc6c919bd587e0da961d861e36dab0dc14b027a36da933c5f11b9d40be6ae870b01d6008c09381c909960b2c02b8605048e092c126830b205e04c43e98f35106e1ea4b0c8dc521ee1ecc933863f2982371ab0cc1c908be02f4b0780bf2bc140be6db8155029a05446e58dbb1af63efc06e902f09ed3c0641687c91e020c2c1878db702a204ca780cf011de637142f783c2ac17373c36582d108c6074c074806b07c2372c2ce816304ba582ab0bc4eb1b993ff621f8ffcac2b02fc6e491a901c20f746dd8d7b1b96373c0b09530832f3bf40cb84411b91065e15a85911dfa3724364846b032e1a3ab09c1d10f02190caca518b867e07448c55611a09a36f2b07c0df1b82583412e8dceac1b03746dd80e11b92037c6e0806b07c2373c6e586cb029e1674b05c96d12d21e3c37487670f991f3e317828a80230044009812f0f9e08baa29c833106a3cd47c4812f001e08ba423c84b108e3eaca295609abfa43723dec0530f7940b613083bf205a3fda2d7c09b014610f421d843f088237146e38dcd1ba25454a4485af1b81408615982b71b8240846df560784c2373a8ced0012339581602b8d5d00ba580e01581f1006200a48008dc29f7f014c06e83e7038a370c1f083e91b8a37241be843d1b9e3cfc2938dc108c202f415782c9059a36fc6de81ef0bea094c7df5601861e36f2affc3bf2bfb17d46e755f988823742af9c0df1f294c360f88265048d18a606680608a4f37442df95f680db01b41dd84f908c60faa036c0dd00a600f431483811b8e01b4af9845b0a4e17d46de82cd2381149e06e8053087a0f0c26687b31b9901b601e86290702371c27c843d077637442df85f11b821cd4afc83c3099613442668db71b9a0704036813f0a4e1cfc13380fb0986184498655f98d8a17c406e8835111642e41268f948c5357e46e885f123261b1441a888b21721cd412682570c5236f42ef95fb83e25262afcc0dd087a57cc1df83bd0bea13442668dbd1b6e373416681c108c2493aaf9c0dd00a610f441a8fc11f12212cafc95fb1b8257ccafa55fb80a6470aafccfc1109610f42308dcd0b2a57d4afbcf3f1b8157d606986cb08d557ce2ca8dcd038a02f415782c9059a36fc6de81ef0bea094c11748c984c2018a41dc381119220ec7e09192a54701cc95155ef9b9e1b1caf885fb08960fa46e587350c5622244168f972bdd57c61298dcea323093caf88805232157c62fd844b1f821fbcaf7c3bf002649aaaf6c0d30576094470555e99b8638762148e1cabbf033c0db8f3c8a5314a46df87eb0fea20a4347863323bb14cc6e3452988ba07440298d5d058e467c19f80dd0a6236ec0da8db7218614a4ae591dc9e77025c2f982530fd61fd4414868d0c66577c6e347c78d8e17cc12982b3009e07b40058013000a07bc6df82c7050a0a2c146833f05ae36e44028fc10f4e464c0308dc51af61f1c6e6844d03763f223e3c059058e11740e89035233e372406e8441276e06cc6dd468d8d8e17cc12982b30f8e1a34226876f1b9a0744af481ef1b7e0b1c79d82332bd70c2c1bb55e98d8e17cc12982b31e7608ba79ec6c70be6094c1598fc900e601c40058dbf1b723cf4117833f058e0a343fa8287105218bc3474fc98566013c7d087c11f9207b40f78869051a36fc34782a105ea3d2c3178914abbf094c0d880a30286118caef91a905cf36ec0d981b705cd577e22b80590d8e17cc12982b3233e36fc3f587f51f2e20a43d1868f0c5e24142148dc321ae0f7c6bd41438d8e17cc05181b1056637242df8dc500b2115c1c58143233e36fc3f587f5109e20a4819868f082218bc20742e7abb237320cbc8691099050e6e485bf1b8a0b4436385f3014606c41598d5d032e36e40dc81bb1b6e3734275852f0a4e54540a1830b0e1608cc2e987f529d2213c2089032832f17cc33e80a3045214cc29a8dcd037a06dc6db8dbb01f2065c8e38dbf0fd61fd4427882908d6159c348419781ba065c8908efb04d60c24173941ca03737242f782b31f1a016c168901b087a110421f8dc51ba2373402c85af01d21eca7c6c00100163e322d7c5ef038a117402c86091b7a373c15982530b5e436c05e8dc901ba35ecaf395df1b8d579e03a843b20355796a1c813eabc73fcc6db45af9b9e18246de8253056617bc16486b30d5636fc03981ef0fd63e843fa884f038a11741e7858f0b2216bc6e486cb087611b46e38411120957867fb8d7aabbf180caeecd5d2bb714bc38555d98a6636e2aebc76f0b1d57566e785bf8b7e09748c845bf8be20ad436480d3087a201440088091f8220ac4279193078616fc348903308d60dec1c085650c5e10446e392371b9957466e082b50d9209340698dcf2ba2574e41a87ab2326001c03055d1900e0b6aae7c2571b9d573636286c71b92370416088c2a0cf419c3d985b6ab970d7404081aeab931e1c05e91032146114c37247638c120b3422f876307aa5454013838f0496421c1b686be8ec7126c3b155c780d20fcaae2c3091c67011408e47638c120744719845f059a0db435f81c90ec54eb69d68b86ab8726945ba832318851d8e29f916d0c7e1d8ca2e55c1913256feadd928315dd56f6632850718954a0eadd834716dd) (q (ReplayFast.packedGroup 6 0x212c7f988cea413054c22c949d23930b043de446d8b3a11b46e6843f20d357d46e7446d8b3a03346e786cb2bea11b422084111ba24964aee4fdf819a118c6e38e1b0876119a7e7c45f02a621ae16187bc90cb0b0c7e7456b819205847f745278fea3e5c41b87a3077e001c031451184ce1842218c4310779143e220850e8363054c15782b50361143e0da804d019a1674362884708d506c63de8dc083073fb46e14153a97a37240a9843f2c6d054ea5e8dc9019a054c6de81b11abe070c6dd9635039a07240e88db71b7203b46e68599029a149c6e584cf1fbe3ea4097818305761f4c427886510d6233c23385110a1e472432e8aed0e3e4822293d0691af615ac2935083829e372a4b3cff70f461f2484140cd819a03444b34fc7853a0a122b5c56b1f8d41be12c8dcea04f09543c9456bac7215aa6bfc3e71b9e41bc6e1456ba97a37240e18dbb01a210f40e48db90ad605346bf456ba55a52f46e481c31b7607446e68599087a034402f8d7b204e372c0a98dbd036202e415d82b71ba236fc1f383c31b8620cc7e08867109615ac233846b0ede386c36094baa55b054cafe8dbca04f58fca5e8dc9036203442ce814f204e053c95654bda0d235ecafb8dcf20d235ec0078dbb02a636f40d882530566033c1ef8dc50bea589ca8950699b9e41a4064963ea0d3054c6de825920d23714b179643255941a6b1794bd1b9658ec7f69068ac77054c6de87a30f9207340e48db7210636e2a5ec1531b7a09640e88dcd1fee1e8c3e481cd039236dc6dc84cf01da52f2b1ac0712c79589e224963683830a2c0b5c32f02d5054e0a996271b76003c0e0962d1af5589e0a9814d1f8f07346db47e98ece1ba20a9c1531f8e1fa4a61c0cf0196259e6dd800f1af51fa60a987e9100a1e9c4b347e98fd258d4a618dc503e2469c6e7926d1ba1530ea6187c9255b06c40e681c903a236dc07692ad1b99530e0a987a312cf259c938c2651af549b615a962692cf373c0a989671f8f098c6e04967819654c23f4c1530fd235ec1318dc11b9e032c4b387a32a61259e3f48d7b06161f240e181cd039236ec7e38db68fd309940a9c0ab02a646e46bd415382a607046dd815f2c6a258a0a9c7e92986054a3f4cdcf24e20c2c0078dbb12ce37446db9635036252346e080cf056a1b1c0a687e902660b6c40387d082a736dcb1a81b11af658bcb1f80c924da372cb1d81532c873cd43d48ff692cf36dcb1a81f112ce590cb22c1511af5590e6db800f2c8305346dd563f838636ea936cd7b2c6a052c9368dd103e2259a936cd7b029603240d8962b298658fc00080031f4a0ad415c8dc124da36fab1fd62f2c6a0324a618fff2c7b07246dc563b9b96133cb1b47e9899658ec6e584d11b8a0f7cad98dc90fd23742b1dc3e11b8a58e626a963783a23732938c0ab016e49c2b1ac24d1b6602ac8dc56338fa620dc1e1563184ba37026d9cdcf04c235ea4b3c0b7048e526c6e28245061617bc0d880ab12ce46e46bd81d11b9a11246d98db709aa58c26d9c449038236ec06490cd1fee370c3d483e30fce36cc6e44967a936372c0e681d11b6e13d46e684cf12cd58c609987d3106e58a2b17c15f1b760704b16c1511b6d58ae225844109b63712b14c4d50785530e18580b729853f1e7e38db8ac4f1b1c16d562587ae370a936cf7306c63aa2834c3d91b853cee02c80bd233e0b2c1608dbf1b7a370403981ef20d2032c79d926c8acf0aec12c843908ba114422b86911b9a37246e380cd2bce159c235562188be0f5286fc2af21be17bc35b50dfa1be51467b98dc0a1bf0e0405283bf106e1eb404c8d5d0562437ca988dbf005607dc779860502a236dca28870aa483029404c82af01ce40544618455089e37146e88dc70be20e049208d7b1ee657561878db702a240b286ec2590bea4372abcc4591b99523606f82672371490601d826701ce3e528ddc5d50c151b7607186dc9b6703340af95788fd31104068859d1b661fa4427846b1fe71b146e74db381a216746d94fbf84ce2226aea8dc08c5737346e785992be901b61c083be801f3ed40368dcb001e149e1f08dc4801f01b46e58fbf1b9a0f9c6e18527237609346de8dcf01ba014c2fa837d08920efc41a8fc11f12212c3f58dbf0592003c6db81c10dba523422d8dc91b8e3cfc6e0823181a61b2ca7f400f9b7a46ec1268dcf0bea01b46e583e71b860df47df8dcd08920efc41a8f8910663cd41868231001e41fa036c52701ba014c0368dc908aa18ac9208dbe8c5736f46e78ff31b8a17d4293806d1b9218ac6e191bb049a03740298889016e1fac3fa883725d213347f58dcc9fe701b47f9488983865232036c5271b9e0374029806d1b8a117c8e082cf0a4d18ae1f38dcb1b9e0f941ed8dc900da3712293cdcf1b7a37442f982bb23760934b1285271b9609a46e087350c5622247cb882b045e58843e3862f0d19149e6e783e907c237242938dc4ac4b373c8dd86c72c4709a46e04ff387be37227dac03b01ba09947ca406589c636dcb128dcd037a01640328dbd1fe6589a26dc3dd1b9101962718db72c4a37340de84cb02a204cc79a87a91aba136c0fc8fb51ba2588ca4d8dc1049a01927dac1bd02a204cc79a87a900b211347da9627a38637027dac1510196096c15a8fb500020172b12c4df23a5588e30491e4a0d317d42f98dc520d2) (ReplayFast.packedGroup 6 0x37341c084591b8d1f3e07c80fb019a1f52036c439053e36f407c8db900b601b40dd81b31b9a36ec230845d001e37446e28d7b0bf6409a036c439015e0a7c6de804f01f236e4038805b014e1f0441887c30fb23e244348fc1107a1f3c6e8806d08ae37142fd949d002649ac12695f11b823f1c3178f910d1d3f1e0118fc6a93b10e41df406d81f236e4038805b08720a7c6de804f014e1f643e1883d0f9e37444188fc101d6008c6e3949d05160cbc924806ca93b371c21c807100b6013c3e1883d10621e9c31792b680db373422e8dc50bf601b295bc43907fa0e041bf8dc51b860f6c1ec8d7b1b9e580412c8ff68f9f10e4075802308be118422d8dc51b9a371c92483810f9d49c60a9825304b237043de8d7aa4bf103c2a98538a35f35748d78dcd089211146e28dc72c42589c38551af9aba49c46e2843d1b9246bc2218dc6a35f46bc241925ea4e313acb1051af8d72449631f870aa11300740a980bf019a02f422a8dc8a05b17cc6e74235a11208d27dfc0f9089a112c2238dcd1b8a371c27295149077009400e815308721104207900d1b910a7e187829e905f4adc6dd47d59b92113c229853e8ad7112c1268fbf1af6499c3ca429f81f6008c6ae824b053e3714288c6070e150a7e6ae80fb0046092c1fd8dd10bde091407c8db900b60a7c2888d7b0faa15ac0dd8dcd08a637247b995d08fab112c0758023019a372422784531b8e37346e78381077e20ec4178dbf0faa20e492487cf87fa0cbc3e7456b9aba0fec2888d7b1ba2112c12685ef00e21e52288cdd1089601441dd824d00e2003c2888dbb1b82373c0d980cf0f820cee403926c853f357407d802304960fec6e88245003a054c05e829f1af63efc0708dc8853f00740a980bd017e357407d802304960fec6e8844b048a09342f780f91b7201c402d8795003a054c05e81bb036637346dd91a9237e574202dc0231aba0abc19d829f1ba240b4125805b1b6e03ec1fd405b855e00740a9856b053e3744011833b205a092c35480bd0d4e091402d8dc5014203ac892806b1af605440a992af025e373426584d10b1e372c2d6949ca0ff054c83f812d026a373426584d10b1e372c2d69640a24b0abc011833b205a092c122824d0bde016c6e280a501321f4c79a88370f520efc0038061298a35ea817cdc92352039c0708dbb1b8235ec0a59530a05b0a7c6e8833b1aba40b425183faa05b0c2c19d80a101320abc0758023048e09341878db724e20544a59429f80b637142b5833b014a026415780230cfa0ae415a8dbf1b8240bc6e383811ee60c3c6db829f048e099c6bd8dcf02a217c4816429fa1aa08fc333829e80b715ac19d8d5d00b6371c03291251ba1019601286090c7e0192892c05b1b8e40be2b582b91b7e19146ae901789461c2a02dc33b202e0c3c02d902f1ba20ae415a8dbf1d523702817cdb7004a1824b10849f205e03fa032d1272c41016e197901706160cec05080eb061e36dc02d8d7b001e36ec0a6812d0f961f54032845f08ba37446e682b9249236fc810c33f1b710196157801d02a6583c05e405ba02e0cec1878db70616028415780eb003a054c0a8812d1e6a1ea402d8dc9118611446e096150179016e050901706760c3c6db830b01d605440968f350f52016c94e836507ea0abc012801d0046054c23190211ba2117ca4d8609017a0934b1091e52c32139424f84f100ca03a2810c56b002e008c33e82b9224a36fc13e8224a02f0cec01191a71ba20ad4a28456b867615ac6e882b9056a36fc6e0829d1e913cde25180fe8fb73cdc09a456b86760abc07580230ad6117c230845b1b8a37346e387db04960c2c80b8db709aa41fc79bcf372981405e011833b055e1f6c187824a8fb715ac22f8dc508b6371c1c084611b9a0cec05280eb1aba17bc1df882f0faa1f6c197924907f603f46dc47db8ad61ac42f7845b1b8e11846e6845f1b8a0cec15780eb02a60de480b830b21b236da2b5c33b014a0264157801d0046054c6ae80bd0ad60a2c6df82b11b821ef40718d7b1b761f5c2f786050c12373c6e28f7306161c2c18795d502be098407e8db7000e3ffc6dc47d78d720ba4123456b855e0cec0118d5d09460fec12583650d7d0fee302870a867736f415982b71b8236fca53833f06764b546de82b71b7e529c19f8025003a005caff82bb1ba2008c6ae864107f637348aa84a32c250fee6de82b71b7e0aec6e886431b8e18bca53833f1b720cbc1598dc102a60abcaff87bd1af600748e18dbb2042372405280eb24921f5c3ed87a7107a0ff41fd8007070246bc6e283d90ad6372aa53cdbd056637040a982af2bfe1ef46bd801d238636ec8108dc9056e36fc15d8dd1014a026401280231aba0a2c3208f9b224e1e04b1786a71b9a03ecb108db7294e3712affcdbd055e054cb1a83750576374422d8dc708be37141c084611b9a0adc6df80a501d60cbc19f8db924921f5c7e095feac6b0aec6e882b71b7e0acc6e082af00461ab47e35021857637440a98455204158be320870aac4f116c31f91ccac0305946e555f7872e0fca2b3c5f30576096411787f5109e20a42b355dd8c6636faa5ec04d009e58046db54bb8882112c6e488c31b8952ceb21812ca93b36ec0a981b5025a0c2c1b793fb253a3d1444b4fef819a3fba956c25129653fce6e292671b8a0df421e83bf1f82))) (q (ReplayFast.packedGroup 6 0x36e48e18dc10e16462c2e1828f1b7d0b5e0188fb923b90a3e6bd8dcb019a118c6ad8d5f1b9e0fcca9886cb04be0e5c3d587ad100e222c42782d708d611a4332828f0b3622b443d87350bce18b21bcc02501f20f542468dcd09be01b41fb8d7b235a03342658db700b603ac19990bf06f2371a1fbc02501f20f542468dcd09be372c265806d1b6e016c075800f07b60fdc6dd8dcf1b8606d42ce850f025e37443e98fcf109e37042368fde891b033401280f907aa127c0368db70ac606f421f83331af60f842784333804a03e41ea84cb00da36dc02d80eb091a04bc1998fa8891b01b4b16429f867e36fa07cc065061601b46db80230176092c1868dbc80cb01b46db804d00b603ac032843908ba115c228845f1b9a371c6e48dd1037a01d406687c3103a213c2678dcb07b2370c6e786c529fd0196036829f1e6a1ea42728d7b091a36f40328dc10ada46b41ec80f91b8515b6a6195311b9d060e1ee83d703050de6036843f1b9a14cc29780fe80cb008c0a98d5d06f20afc80a88c3297601946e4448d89ca35ec14f8f350f521f447c4805b07fa12346e0809b06f1139614f87d3109e003c1ef83db07c236ec6e48dc31b9616747ef846d1b820de47e795f8891b016c8378004830746b40c14005800a01821fec251255a0016002822c853f01b46db802502a635741fe8097014606f40da81b906f237346dd8db91b82003c07e8d7b053e36f412884e507aa123485991a90287050c6e844e580da36dc07584cb09be46b4098448d86f2370402d802502a635741ea85ef216608cc6e887f50d92213c414846b0d221644aeb429f812e0b2c14f43fd80da36dc075812d2c8a0fde00783e1210636ea1bcc2c100da36dc02d80eb003a054c05e87bd017e038c6bd8dbb029606d40968fa506673cd400094b0853f01b46db80eb004a008c6ae81bd036a06e46e68dbb1b72003c2988d7b0a22091c1ea824d0996137c8d695751fed019621d8dd11b8e182403287d681f3435c6e7406d80da03e40e0c2cf1ba103e603680f9032f0b046e040f980da03e41658dbc81f357c407c416b858e36fa07cc0f9088258ac2258fbf1b92372c6e285ef07ae0f7c6e18d7b1b9e1b1c86b87ab111642e207cc0f929863cf46e740f980da02ec05680f91b72016c00e8097014606ec0d98dcd1b761ecc00791c3059637446bd8dc11b7a09440b58e0b1b8905ae0a981439e76373a036c01d02a60a7c6de806d017a02fc19983f71ba20ff46e3816b1b76039436e8dc1032e050c6e74197803a054c03680bd02d636ec8d483f71ba21b746e086c908820ccc05f829f1b7a03e46dc807106f23f220b5c4e51b8a0ff46e383f71ba200740a9806d017a02fc14f837902d6113422094bb1f7e20ec6e68dc91b82174c31784eb032e55248068489091905ae07c8db903660de41fb8dd1066600740a9806d017a02fc14f8dbd009e01c402d80eb0046029c3e087d910d205ac95186931b7e18bc0e0437987ee374414f902d1b7905ae07c8db903660a7c6de83f71ba21dbc816829f1b7a013c07c8db900e2016c00e815300da02f405f80a70fb20ccc0758f5f061605ac1bc44e587ee3744199801d02a601b405e80bf053e36f407c8db900b617ec22584e487fb0fdc6e88333003a054c03680bd017e0a7c6de80f91b72016c22383fd1b8a17ec272c4e51b7606cca8944e5817e134e0078e0b1af50ff61fe876f07ee37442238333003a054c03680bd017e0a7c6de804f01f236e407d805b004a357426983d50bde1c2c2e98dcf2b9a432c34881b3113636ec3f786dd045e1f1c6e044d387fa1dbc1fb8dd1088e00740a9806d017a02fc14f8dbd009e03e46dc807100b6132c2728dcd0376029c433856c87fb0fdc6e88447003a054c03680bd017e0a7c6de804f01f236e4038805b01d60ff46e284d3027213941bc8dcd065e06ec3dd924889a70ff46e283f71ba2111c1fa8333003a054c03680bd017e0a7c6de80f91b7203ec02d80eb004a0f542f784d32b2a37321fec3f71ba20a7c6de85fb0bf10fde199801d02a601b405e829f1b7a03e407d80251aba0ff42fe91251b8e18c48d7870b0c820ddc6df830b02723dfc3f6883907ed18c66ae80fb0bfa44946e385ef216617e46e245fd87fa0ccc00e815300da02f405f829f1b7a03ec07c805b004a3574a2486bb0bde42cc3608dc50bf2371c92f840f0822120c8308dc9061610f42349065046517e6199801d02a601b405e80bf053e36f407c8db900b6110ca8981b31b76003c3c98d7a89a7013c03881bb1ebe029c18587d906f20cbc92443fd866600740a9806d017a02fc14f8dbd009e03e46dc807101f6016c0758025004635743b787810e1637340dd81691b8e111405387c10f861f644338f89107a49242b6832f09960fdc1458dbf20f23dfa1fbc62f0ba60ff4b1083811b890cce036829f1b7a0cc69388dce82d318fc92f406d853e36f4ae7829f1b7a1f3c0368dbf0872013c07c8db900e2016c0b48dc508ba115c22f8dcd1b8e37440dd90e70c661f0c3d1883d256d05a614f8dbd0f9e01b46df81ef0872013c07c8db900e2016c0758d5b1abe1f546e8846108b637346e381bb0702029c41887c31f421f647e0883d0bf217f4924816929820ff41fb83310666134c31890228fab07bc21c80f91b72016c93585fb0fea4a8c41b81bb293a) (q (ReplayFast.packedGroup 6 0x3e5c167900d120a49643218dbf0fd617bca2e962080db017c6e684491b8a0f746dd8d7b0296372c2cb896880cb039c432405f9af6026c05180a500ca054c02f82c3206d019602b961080bf37046dd8d7b00be36f421c8153059e02f43c0806500da14cc6e384431b8a1824244907c80db054c21c87810b1e132c0a5809b00b603b445e8f350f52096cb02406582a63bf202fc09b01460294826405b80ca37140c18db900b6112422191dd1b99016e0c18db900da36dc02d80eb003a054c0978dcd01f204a40b58dd1078a118405e805f1b9246a482380e11b7637046bd814b1bbd017e094812f1b9a05ac6e883c502ae03e40368db700b603ac02f8dbb036a123202fc0651b8a029c6de801d02d637440978dcd2912370402f800f1af657f4975405f82d637440538dbd025e373400e805f1b76003ca448d7b04a2370202fc12902d637441e2812f1b9a055c07c80a71b7a01946e2806d1b6e013402d80eb036a017c7d488311af6053c7e0846c82d704bc6e6812902ae03e40c18db900ca37140368db7002e00740b58dc1208e372411a824d051e36ec02f95f31af50a3e11a824d025204bc6e6801d02d6370407c80a71b7a016c0328dc50bf646fc071845928b20bcc8e88dc70d8220d4434829d2bba1a3a11ac129025e37340328dc5014e36f42fd815701f201b46db805b066606d42698dba82d701946e280a71b7a17ec0978dcd0252055c07c806d1b6e016c00e95f1066606d46dd800f21b635ecaf68dc8825307040c18db9025e37342998dc701f2029c6de80651b8a17ec8ea863302d503e60978dcd02520334a618dc901f23702094c0651b8a01b46db84d11b96132c0538dbd025e373402d8129036a36ec00784cf1af6374412a8e0a825301b46db80a71b7a0c340328dc500da36dc2688dcb099604bc6e6805b01d604a411a8dd1078a133cb208fa4846b029c6de80651b8a01b46db804d00b617ec1fb88311f821fbc11a4129825e37340c18db907aa04a46e080ad014e36f40368db7009a016c00b88310fde0a3c6e882c91b7e3dfc12682511f2a35ea147c0651b8a016c2fd95f1046504a60538dbd00ca37140368db7009a016c16182bd1ba236fc2fd80731f021b9a053c2cb014d032e06591ac814f04bc6e681831b72054c0538dd10f0215b2053c0a7051e04bc6e6815700ca37140368db701d6008c2728d7b025217bc1e18833106e3cd43d6850f048a0c2c0a881308a1f01b46db824d06f305447fb412989ca35ec0328dc50046091c8f295d0814f0a3c0978dcd02ae060c6dc80651b8a01b46db805b00460de409480a71ba213946bd85331b8e01d4469856b0bde091a053c06d1b6e0de4094812b025e37340ab80651b8a013402d80eb078a11840538f350f0241fa1bcc28f025e37340ab81831b7203f40368db700b603ac0118d5d06f235ec0078dbb036a13946e883fb078a092c1858fa489cb01946e28dcf291a16fc6e0437980ca37140368db709a2372c147812f1b9a055c02d80eb00460fdc1bc81b51b761394057850e8adb05e41ba450f825e37342d6815303d1139626580651b8a01b46db84d11b96133c6e8801d237e2222267c4610f02474a1fbc12f1b9a060c6dc83d580ea47721bcc04d1f4a1f0c3dc830b106e001c12585ef11610a3e0978dcd02ae060c6dc806d1b6e013402d801d02a6372486d84531b7602f40da85331b8e01d443a87a3205e373a0abc01d02a602fc06680bd08a63722097c12f1b7a0a3c1858157298651420abc1831b720a3c1858023025e36f4165824b1aba03f41fd918d1b7e01cc6e885ef048a01b46db81bd00ca371426a804d00b603ac00e8fa90f8615ac41b8dc902ae371c0a694cb1b750a3e0978dbd059601b46db81bd00ca371426a81831b7203f402d80eb1aba0a3c40e807300ea36fc6e3833f1fb61914385428f80ca37148448dd124ce0a3a097c12f06f237040328dc507aa37442fd82c100da36dc0de84d500b603ac147927d10390f561bc8dc100da36dc0de80651b8a13540c18db900b603ac0a982c321120f1440e83d5061636ec071836f02de078a1e2c1831b72008c03980751b7e0f146e343d586f23704161908900da36dc0de80651b8a135402d80eb09190de60368db7037a01946e284d500b603aca6183791af6003c6dd83f71ba20f54246c14d1f5111b66bf8dca87ab008c03980751b7e371c1ea864320090fdea61806d1b6e06f40328dc509aa016c2fd95f106650f560c1902086f3530c1bc43c58c8605e4145437980da36dc02d81bd20990cce874951107890a3e0328dc500da36dc075801d02a602fc06680bd1b92114c2278dcd21b2371a0c1c16700da3cda065c5ad03d101966ae80cb00ca36f42518510825f01b41868db680cb01b46db830d00c903e600e9094819701b46db80eb004a03e41ea84cb051e37241ee83df1af646b406580a3013604bc7c781828197009407c828f1b920f7c6bd83d71b8600c41ee806d235a373c1ea84cb1b6e03ac00e815306f237340de812f06663cd405f80cb0f5202f46e08063057e09646de4379851e372400e8379212a37021bcc0f9051e37241ef8d7b1b9e01b46db801d02a6530c12f8333036a36ec8d487b31e763742147c02501f20f5424f8065061601b46db805b003a35742468dcd09be0fdc6bd91ad06f2028c0da81b91b76) (ReplayFast.packedGroup 6 0x371c21e8461070237341df8f1f119d00166de81ed009e37446e7805302a6094c0e080bd08aa00146e441c1809e070204fc1ed1b8a373c14e8dbd0bea027c36082b91b82094c56042b9809e374404f82c305e50a760278dd1059a4c320f6c04f1ba23f3c6e081ed01c23724007960b1b7507b60278dd108be014c0d8c15309c9013e04f8dcf00a6016c02785ef0be617c46de8dc523ce36fc1ef8dc9019a1104362803b03e200a41bd83830716370c1fc8dc6809f06c46e4804f1b8a112c6e7809f07ca370c1be83bf106a3e240f68dbd01c2014c0a995ef1b820a746df82570fd50a7680e82bd053a11dc17741ed83da245c0278dc50896027c0d88dc907ca370c1be83bf106e01440078dbb23ce36fc15c82db2c3e1f0ca6191e51b810b6e04f92ee83db013c33e805300b6184401d81f1237600a20d8c1b11b96013c6e28dcf0b7e370436280cd001e36ec1f38dc302ae3fcc7e08dcd109648240f641b185b6245c0278dc51b9e1b14066844b00a2003c6dd92cf1096213c7e083bf07860e042668dc71b9a0b9c22c81b10f850b6e0278dc51b9e16fc6e080df0d8a0334225867d001e36ec0a98611202a0b6c6e183e71b964b3c4258fc1077e0f0c1c084cd2af2371a16dc04f1b8a19f43088dcf02a616fc6e080df202a1b14066800f1b76055c7f98fc11b9a212c22c81eda9fe371a027c04f079a013c6e784511b921b140078dbb08ba37342cc81ed1a4a0f842dc41ed8cfa013c2288dc9001e36ec22e8dcd0b32319c091878f2af9013e6e7804f2c62013c0a980df202a573c6de404f82a6013c6de81ed1b82037c80a41ed809e36f40f882db1b9a373c36382d10cfa027c0078dbb059640d41228dc90dc6587ca5e844103d90b6e6e786c705a219f404f800f1b76014c0a9844d036e0b2c05e824501c252f46e486e303db23f47bd404f809e37342268dcf001e36ec0a995df23923702027cdcf0362003c6dd8153009e028c0d98db92b9a14a2027cdcf0362134c6e094c30d8e0b6c027805300b6201440087ef21ce08bc6e381ed071600ec01444d382a6472204fd623013e37241ef809f1b920384029815309a6415c6e844e5859e02f2269cdc5013e372413295ef1b7911b641b92e8813f027c1328dbc813f373c365824d001e36ec02d81530566027c6db819708d2371416d8809109e233c6e684eb027d0b6ea6182da88d30acc21e85f52bea212c7e087ef2115027e15994c3049a373c0078dbb036a027c6e2843d1c25027e234824d013e003c6dd81b50566013c6e786cb2986014c7fe8dcd2c1a11b4246c4410f663742236c2b3009e3c7204fc00f1b7606d4159804f2986373c03a809f0016371c1c5845707c2372c0a795f51096211c3f784cb20ea08ba234c00f1b7616646e6846900ea01c4aec8dc688d3003c6dd859d1b9606d4159804f1b9e1b2ca61824d07c20b6c6e2902510010f5621e81b5029e13441ea800d144d0f560a783d48863530c0ee43f788b621aa0cbc00f1b76016c2cc859d032d0f560da84d10861055e21e906c8133003c6dd843d08c218aa002cdc51b7a0acc06684392322374422d84611b8e373400295fd2a25001602d8153036e06f46dd8db7001e02646bd94c1106a20dc7c487ad02ae00121e2cdc108c6117c37181f108ae371c03a845d1b9a117c6e886cb0872092c123824d051e246c7bd428f837a58720c1d1e5051e372c22e805702a60b2c05e81831b9d0cb63658dce851f0f6426f8dc32a2a00c46e38dcf23ca370412f86cb1f7108ce11f8dc10466057c4d74235a0562012119c25b02be587c18594c300b60c3c6db8fb3100e206c19682331b7e58143d187a90f921f9c7cc8a0f256236e2119d4c32a3e186c6e741979b963f9c6e641839b82097c0c187a9103202b40b286b706163f120c1c0bf23ca37040b29530828b016c0a984cb09a236dc187814482d7094415994c300b6054c3d387ef1fee0ff48d68157861604f2097c46304a2530c80d412982ca3fda04dd5e31af5026602d8153012f132c09f4011a98637040668dc902a604a44618dc5013602646db962d002213546e6903700ae09846de85f5061a149c1194011ac5a36dca618dc1019a37240a981291186371404d8097013204bc6e6903708a6015c6de92710bea0044a2983be825f58b46db94c31b8203346e481530252230c6e2809b025e03e4b1480570bea36f2097c833106e3cd43d692af00062322094d4c3032d03e60a980bf019a3724a618dc110ca374446180bd1b8a113c8c983811b8d018e15f8245061e36dc0a880f91b8a091c2f7815306fa00c40948dd129760efc41b87ad2c0e018a094c5ef00ae054c6e7812900ca3722094c0cd087a575207cc2bf048a0c3c6db8247061617bc02b805b02a63574a4d838d0a2237446e7948d297657346bd88c3005205441308dc9005603347f78fff0f561eb46dc888b109e42e42348dcb07b2370c29a8e1a814f01640a980a71ba2019413540a7814e371c1eb8dc302a603e4461826a81f3373c6de85f306fe093407c8dbf057a09aa07cc7eb0fda20e446540a79b7a09346bd83d71b86029c6e880ed032e373c1268d7b2986435c19d87aa81db0f5c6e180311b9e114402c8153017a230c80680bf1b822414030862f0f4620ac34640a7871601641268dcf07ae370c6bd81531aba01946e090d70f46)))) (q (q (ReplayFast.packedGroup 6 0x35ec02d81531aba1e8c04b8dbd0132372c26e81f901363f5cb0d80648137003c00980e71b92038c6dd81430132372c2708dcd0b32025c6de87e3017e00146bd815f2c3e077204cc00f000a35ec00980971b7a1e8c0718dbb017e02a402d8d5d02c23fb404c40978f4600146bd8255001e004c0718dbb017e00146bd815f1fed004e0a180131b8a13ac6e684e31b9600146bd8dc100ea36f40b587e51096025c6e4843f0b2a41a204bc143002637142758dcd09c6372c6e080051af6003c0728dbb02c206dc2cb84308027370403a8dbd056600146bd82510286132c04b87a3105a3e5cafe822f00260f0204bc05b02a604f40028d7b1b8201d46de82510286132c00780bf0616025c6e684e10251025e15980051af609440078449012e06dc6dd91a90c520ff400390a90fe9025e00780bf01f101d602d8153061e04f2032c24d1fed01662808507188d003e02d8153012e371403a800f08ba37340de8db7027e01d404b8dc5001e11746e681bd019236da007c075000a35ec0a9809b1b6e06f40da8dcd1b76032c04b8dc5000a35ec0328dbd013636dc0a98059233e36fc00787a31f2e429204dc09b0287016c0a9813e801f00146bd800f00ca36f412894c31fed04a60948dca813701d404d80971b8a01640028d7b001e01946de825102a603246db81bd1b9a1ecc0a140c98192372404d80971b8a01946de800f000a35ec27184eb1b9637342ca816b109641a203ac1b11b7e026c04b8dc500b2003c0328dbd056600146bd82512986012c0a98197106201d46e38457017a0b246e881bb0bde3e320ddc0651b7a40b448b41b18136003c0328dbd056600146bd94c3009601cc4188197800a35ec00780651b7a09440648dc90f4e065c6e180971b8a0f640b54197806218a2064c0c9012e371402c8451036104be0da8dba8193374404b8dc5001e01946de80051af60944a6183dd02d6373c402926c8137025c6e28059001e01946de80051af60944a6181530872026c06491ad233e36fc0978dc9032e37441eb8dc3006201743d18dcf1f2e17cc3f5412f825e373404b8dc500b212320cbc12f1b9a025c6e280590f6504be04b8dc500b2054c21f844d088a37246e88dc7059e3eb2064c0971b8a03246e6843f09b5032604b8dc509be136c0028d7b0146025c6e2800f00ca36f421d8dc7025e545204dc0971b8a01640028d7b001e01946de825100b6054c09e813f061613ac6e6843f089a11146e48dd11b8e373c7d682c91b7e3dfc7cb87a321ae589204bc05b02a6065c051809b012e03220cbc0651b7a57f400782b3000a35ec12894c30f25032604d8055032e110c0648dc6832f003c0328dbd056600146bd8251298603e6afe8332819303246e481531f5a003c0328dbd056600146bd82512986382c6e88dcf059217d46df87eb0fea3e5c41b87a30782001c956409b801e01946de80050135032600780651b7a0acc0028d7b04a2530c21e95fd0f25027e0c18dcc80cb0b2c00780051af601946e2825b013d01960328dc900ae054c81c409f80ca372402b8dcf001e530c0028d7b02a602f422a8dd10676574a032c057001e0b440028d7b02a6373c12f80bd00ca0f146e285bf1ba207c4230845b049637346e3830b051e587426a87db2982000c07c40659b9e01941e68dc480cb17bc21c80051af6003c36581530b7e3744230845b1b9a371c7dd8fc1109657d4467859103d236ea007cdc1001e373a008c2bd11dd003e00785ef013e003c0a985f30bea37446e282c326c9003e007805700aa0c440078057000a35ec6de80551b6e054418688e6801f00146bd8261001e37440a98065002236f2032c06502a6405421c83cd1b8a065c6e4844f08a649046e38dcd1ee600146bd8075057e054c6ae823f051e1e54064882e832f00146bd805b1aba07c48ce8dc302ae00c407cc8370f5a18a2032c065013d03360fc824680cb003c6e881530023004416080bc80230aec0028d7b02a602ec21c80110f263714461845d08ae37246e68dc70d8a579c2b381bb03de36e46df8061867e3aa2008c0051af6016c0a9801101f220d47c48f290279003e0028d7b02a601941618dc9017a033421c845f08b637146e38fbb106a3e24030819723ca36f43f5800f1b7e1ab475482a1067e4b520cbc0051af6096404fd1e51b7901860a980651b9200146bd845b1b8e117c6e28fbb106e1eb441a8f890872033416186b1001e36f404f960700c1027e0028d7b00b63574b0140999b86013e0f8919c801f00146bd81532bd64372002c15300a6013c6e8809f001e00146e082c305721a7c05e4005801e013c6e8805302a6001482b8dc8800b003c04f85ef03da37140278dd100a6054c21e8005059a02f422d80991b8e212c1c09590801f065c6de8dcf01be37040708dc903da371421e809f0bde014c02d800f2bea212c7e083bf02ae0e046e18dc7007a07c4a2a400f813e013c6e881971b7a18140708dc9015e003c6dd81531aba16442cc8dcd0f0251742c7419783da37146e780e11b9210f406f8dc1017e02bc056809f0bde003c6dd92710566065c234409f83da37146e7800f1b760a746de85f5013e02b405780bf01be03849388dc11b9211a4159843d032f065c94a9512813f07b46e28dcf053a36f42fa804f1ba2003c6dd805302a6027c0028dc100ca0b0c1fb8dc9017a) (q (ReplayFast.packedGroup 6 0x101c84c42358a0e1bd2119d5b708961e5a117c023002e0882116c4650d9907e6338878f1e0907de3c7917283db19548ff41dd8f0e0b8435241c1a922084c88641bd8d36423a0ddd485221906de1cc893483630f3c9a341978de61bbc2a591f0830f17541e8860a82d7152c0b54183815e0db42bc87890a32496c2dc855b03c505ae08291f082c3009400d811a82af055c08281071449055e53481031741050e95981430a161434661415393c655aa0a5c4592379050e959814319fd051623c8f2282874acc2848cca827b04f44f389d109f6277209ec13d13aa271a09ec507266104be05b8246825335846b1911e81f3015c02740ed9b2a2bca074c39714f1032e2a980a681930d3c33280790a9a2982053c71d291d028e329914e81430e9c704409f84de0bec1a38334813b13f404dc49107321524257409787ca3cfc374407583a2163a036c66d04fa1932032c4072139018e535854b0a8e335a030c75d0eb6017e21690290869017633c942080b7381c0aa81651b11012e16791c080631d74653402b85861b64178401386fe4692007c6790017154c21b40098d6a1af422d864c800b16f429240038cd64352000c003061600c46de8f7300060c2c0188dbd0056002c6db80051af600246dd814b0002029400780bf1b8203a415a82b1002637446df8dc51b9e3bcc86f85ef1b8e433493795e8800700c46de800b1b6e00146bd80091b76052c000800f017e016c0018dc1056236fc6e781f72a62012c3d1903b1b71000e0188dbd001e02a40028d7b00b635740f882630005012e8e382f50aaa572a018c00105660adc6e08dbf006201846dc4031801636dc007802b000a35ec0048dbb029602fc4b3402b800a36ca004c001001e038c6e082b31b7a0024000800f01c637041588dbf056a37441598dbd014a02840058db7000a35ec0098dc500561e8c78084cb028a13546e584cf1b9900ae00780051af6002c6db80bf06f1004e00082b11b7e0ad46e882b31b7a0294050800b1b6e003c05f80af000a35ec02d8d5d0c124d6c0a884cb2c0a3c043d14001801636dc00780bf000a35ec00080a30056004c02f91a88057018c6e080051af609440158dbc802700040028063001e03a40188dc71b76012c6e2800b1b6e02b46bd80131b7a029c24380ed00da3742018c00b1b6e001422384450061004e0058db7000a35ec0a580631b82004c000804b1b8a003c05f81f1234e373c6e8823500b900ae015800080c70004051800b1b6e003c05f80051af6039c6e4805f80be5842009c0010146002c6db800f017e02bc05680051af60c2c0098dbd00c6038c6dd814b06621fca031c0010616004c6de8063087e3734231804b1b8a028c0058db7001e02fc05480051af6370407482510b5e1fcc26f91ac80c7002c6db800f000a35ec6e491a901ce36ec45a8dc080bf012c6e280051af610fc2208dcd1ba218240c140138096371400780051af6004c131823f00be36ec8d4843f013d017e00282331af5017600780bf24d9004e00780ad009637146e7802b03e2002c0028d7b048e004c6e086091ba21104363962b1b9246b4244896c8097002c6db800f000a10f422584491b9246a4018cdd100be3732015c1f1001e02b40028d7b049a091c0098dc104be373a009c00f015a054c07394bb1b92374421e86091b89002600781f1049a02a40028d7b00b635748ce825b1b86018c6e04001801e02a40028d7b00b635740328dbd0002093412d8dc103e2000e02780631b8500060058db7000a35ec0a8800b1b6e000c097800301921e8c416800b1b6e06f46e680651b7a000403a80091b8a003c8d4800b1b6e02b405480051af6016c6ae81f1009e370c0ab837d212217bc1de8dcb048e132cae884cf1ba1002600791a9001636dc0de8dcd037236e40028d7b1aba060c2988510800701946de800100ea37040058db7001e02fc0028d7b00963e7c015800300623e946e1830b002500060058db7001e02fc05680051af6054c0398071013a00040048dbf1b72017419f87a30f9241e40964065800a35ec0058db702a2025c6e095cf001636dc00780ad000a35ec0a9809b00ca06e40de81b51b7237346dd91a901921e8c7cb80cb1b8a57b46e890610f020c2c1ba8f7f053d032e007800b1b6e06d46dd91a9037a37340dc8db92b9e02a40028d7b00b6357429880cb1b860cb416b40cb80920e0c7b240c9801e02fc00295e080cb573c032800e8137002c6db800f017e00146bd807300e202746df8db9030e1fca04bc00b1b6e003c05f80051af6038c6dd81b5209901d60058db7001e038c6dd81b500cb02fc0028d7b00963de2009c1f1001e02b405480051af6016c12585ef005251541c18dc71b8a23546e7400b819601947cb800f0026050c05f80051af6357404b830b00ea36f4064824d05c63dfc6df800b057637447a6870b2c1213a46e2400b80ea36f40328f97012e0c2c064824d1efe36fc00780130136032c0718dbb017e00146bd804b045a002c43a81b32041032603a8dbd000a35ec12a80c88197003c00980e71b92050c21e843f2c2e3712064c0751b7a025c18580651f2e3dfc6df809b0286003c00980e31b760cfc94e81a5283a146c940409b80ea36f40328f97012e0c2c7bf8dbf1d52004a04cc4dd07e1025e0a9805b02790196007801301c636ec0a180bf000a) (ReplayFast.packedGroup 6 0xdd23e0c1e506261f0432a8bf913591f0608f8b810f823f6470a4bf9823e23b470a81d7148906ee0dd945c977f4ccc50c4af38ba65172535ca610cb6208a530cac517060c7c4d94a27a0321b82512cd271a5a239469a49f7a34225b22fcc27506ba0d543b5916d218616542dfcf851f39165624d876b0eca1d7c2c18b4f25ca51741b5836d0a6e116c861839324b218fc0bd84f70046180c2ee958d0d7109d61ac82750a3a225a189ccc718d109d63af835904ea3c8410683128a2f15bc00f427593ee16fc2fc834306aa0d641ae89170a2e165424d8b7d16d22dbc32a82752a0e2e024fbc5f909361d7c4fb9507144a289c32a83171e423212513cf21267528965e9865517ad27de2df85f924a60d741aa834306b2245c28b8595093627dc5e9890b0caa2f5c8918585203228924fbc28d04ea4bdc18b874084eb1cac0b3875f068622ac41288e10ee619f413a45bf86ba1dac1aa834306b2245c28b859513aa4bdc2df49d58936160c97290c309e117e63af8359122e3c844ea459593ee196c3298c3b0936312c2ca8c7318122f4c5be914b2a0e31940b385f9115527de4fb8c8b1882113c4f649f78936303c6208bd913da541c89181670ac622ac7f088a093db31d432a8c828a23144418849eb93d627b432a89f6944b1d7c3b486e90dc2120c0de4517a126145a50bc08b0235283e0e4907093d7196c32989ea8a2f245c1ac875f0a2e570a4f1d14d093613cc07982ae93ab5404621496d862251f406649698f8231a248bc75f0e72245a4b3d2590a6d216e25a885b099d245e48b876512ce1734a2e4967922e195c1ac933c922f0d6448b89298ebe1ce2411cb7d135a0c7c55f47df89c2430c8b645f990461f7c9a585f892371a5c5a749178cc231dc5be8661271d243e5be938f18ed23f6a92853c91df1c9438f8bf883b706cc0ed46338aa218ca321c6610c8518c607286308bf30d342fc45978e4e165a3d3c4510f4d239e1c9962687ab03441ea47f98e521fe246ac4032b0d0a5632c82948ee3196c3b848d3838a3faa467c54f26ed23262209032900b008c40248c38cea444a45ec51f22c522d622191ce819719e406542bf861e0afa458c2a31ec1228e14692828057039c015489d8a9e560244dc7812a79222e33890a69113174caa4487585823ec2162c057058921ae28a913890cf1dbc9fe47e78e621f9a1bec78906f921962a89108908f19a484d483b8926550a149c663052520be02994968e071c4c381482d89363d6a415c6672869208632a927e9037195450b48198caa3ef2407c441276d0b7e33082de901b194c7c144258a8e1092405c661125120263879360900b005ca2048018a924f323fad27b26b11fce00b905c8fdf154ca2247e78e3e34423f1c50713a91f762a991948fb31e1c90e47d78c8e193422f93008fab01147b241db8186076a157c11b023e011c8ae42498492091c18582af1f491f4634f83cd25ad1f3e08a810f25851f262ac867508f24b4a00fc78f003d1f1e17a924c8f8326c40eb8a488f7715141cc85072aad16962a285a48f7317142188615272e06da3dac56529291eb633990ae8337158429e819b25551e9e3d384228f5719d41d983a525121c242e89537076a4efa3d3c67924c91e8e37086df1ee60f5c30847978cde55923cac719242d1e4e39086170cc61bd23c6c58721451b9e24486dd87e641dc1f846b786ba308a116c65d04591a96a50932e8d271c4c8f8468f847608fc35c468d8ab24162321c549113905ae389816a8c830f3c24984ec8c7304148fa4633a2ba3874884463188aa012a26ac4d522e118b60b3934283ef1c6c0fb462b8f1e156470f46298732124408287dc8bfb125457a90808bf70c1c08f45f98212152c0c645f38bc6203c26745f18be235343448d508be31a043418d4a8b7f4d7c64645af9a9e355c33f8d548b5b154c33a8403074610d22cdc2652a35166632a890e8b2f172434486008b2b291432d8a4a8adb1614a1f429b869e01e42a68f09053515aeaaf83108517174c2eb828a8acf121429245358cca55fa294c3a92511149e203955909460474023803f2475146e666850b13bd143e326864705921af2277c8a30d991396ab386e889b7157426044d58b6e13bc2dd44d389e603cc84f44cf85f20d14182448d8a8e1e32234c35702e62452165c1a1086d033618882cb0199092e165824a88bb07241bb44538c7221da228c66b24c9113e2c1849b224511362ca932e8893198c43c880b270a178a222c0650e12541a21fc7150a861424083843f0e2a150c083880c887f1c048f844398a024e52218c4fb01350ff63fe908687f313840e343f7864a189418d8992878b121c2e043c189c2548a1dec103020e28fa1c0c1610bba3d4400c811a86fb15f4358878286f713c4276813923690de6506834714690cee1a7834916210cce3898f668027111c00943319b62105c6d7432d9baa3912186c0190046047217ac2cb0f690bbe0568bbe85cf107c20d8ec085b7044c08692c285af1d1ca6b42c38d02412a15fc1cd05960dba0d4c1ab007e06a215ec045008206b215dc26f01450ae645686f70bc10ade1cc9204856703dc9ce42a18c6e208419a429fa9ce4fa214ed2c7209d0a3e74c841b1bc9097e25184a11e31096e3c7915a84b315d4a1f42558cd64a42129c02705060a2416492ba84a3))) (q (ReplayFast.packedGroup 6 0x38bc71b843d056a0974a6340c3807609947ca80ad019d029636581da800f00ec1328f95015a4c3400683db07ce001c05285cb2bf5029601d826500a656d480b804e800f049c2cd803b04ca3e54056930d0bde0c2c82d8f3f1f6a0f94ada81f100a6013c80080eb283203d407b85d30b96181494c903f04461b8c14682fd06b2044439f90490cf20ab41458365000e0294061859d0492076a061c43d0896500477640078822053c00384d1078620cc79a81550261001e02680071bce39a47528e871d3a01bc0dc825d101d001e0da814d025a1f2c3e987b1106e213c1df8007018637f470188c91bdd053e20880bf015e438492f80750b221674233884b109a3eac40b8807029e3b9475d8e93056a097416a414f829e3a040aa825d0e6a0caa0a7c1b5029e04b22ced4011db90f5621e844108763b6a124c7df0d961b1476386cb0d8a390c1ea8ebe83b731d46448625158903c622086c908d50036006859a81a3112cb19400d84ca07c401d800d2a32091a006c243001a099401d80cf83e252641cf8ca6801b0f9c1ed83e5103a033c0938d4d029a00347758edf09a203d473c80f704ca07c401d8f9520b602b46ff930d030213cc8d08951021a088a006cd4d01ea03ac40e80cf036a166c18583e707b609940968fab0fca00347718e730b3a076c82d8df6801b03ac0da830b025a1f4c41b80d101ee03d4132803b2b6a07c421e82490bde0f0c1df84d1001a03c41fd8eef1e7e0ad47624249a3ce383c12440f1836a10f41ea8fa501e239ea6a6c265007656d40f880532339033e0678d4d1e7e3902067c81d07b609941f2803b2b6a07c402980cf1a9a3954727843d00a2512c8ce80f501ee38a48d083fb00e206cc81f8e5d051a0ad47d14d4d84ca00ecada805301e6013a6a2c0f31f5e04fa40ec3db04ca3fd474a83e51d3e10f41f38ea3007656d40f880531e7e166c7ca905b1d120c2c05680bf1bd24c34037919d01d603cc07a80f71c6a39ac1fd84d103723a9c15a881c9a574b5c2e5838d177934962e081c50b6d13ae275850e9a3b12141f546318f1216ec31885b69a231d1443c888f1132491420c923499ff26cc1918b8298671d0c3a38c3299bf347468385651a89335e0da8e66999b36446cc81b51b1d332e6638e37036638aa663c1b9036a39b21aac35504fa402a661cd291a55329627e940495e72bcc52d85471949329e02b8029048e128c8d04c238ebe445c37080e71fc52fde0bc8f3697e33d1c910912283b31c6c0ec4be7a71a43d40514015802a21925dec053007255725cac1750b0a45b201ec03d07712d9e24d84f094bb2ef42a5854914b9263e5aa8b6316ce53645ad49858bb21034327483182ae256c08489848be317c4418899709fa263a418c4ff0a162fda2f8c98d17ce14145f84185892a128c08e410b8882337a077c54f0ae214ea019c033018a0a44077818502150ac61cd87ee80e701cc15888308b5f17c42d748b5916a407ca604a278f1e156423f86e9086603645134b5f8f0e52da5a1c49709324f6a3dfc54907321efc0db4a278866400c2164a1b943632c43328b549437198c3308b32942f2d7c5aa86591a7d282e33186611625000e203800293c7126450b49718e224db2369c4650da525b61d48846925300a42ed91f6921b1d7c3b486e88e8315e489f857b838641c219ec57b12e1040e19e8a0b14da040c5d2458197ba0c6c56444eb8d564352060c1fd041600a2016c0c10059133e2499170866f34dc0f185ba80ab015428c875f0ed601541ae93430ade42f42db85bb23560bbca65405580aa24a41aa835d122e0d64a0f40558ed6126c19b853912520d7402a83590b02133c3a18563068631b45268b850a8e1c5444c886f09d613e47b789b489d72e1438a8743068629342a3889911b2158c24d88d711421c9c5ed8c7f13c613ac28844cf92520d7402a8359051a0d0c3a0936b0e86018c4568f53170a25ec26745818e861dac24d83370a7216142c0856306ba01541ac875f0ed20d0c387871f12da286c0dd8899115a21bc46c8f53252619f451388090b3e2434a6884630dbe31445c18a4b0212133a513ca1b12da143428389a693ef14344cd490d8e1e0d0c3a1835d06aa28d42a3889911b24a4c33e890d0e3e2024a6889f7181d286e4b6833706ba286c8498b429437126c3b585390ac601541a188c492db0d643b2d3c116f50cde02a896d06860cdc3b28563118a24a41ae8359177e151c2a593c106ba0d6450d909317310cde1aa835d122e0cdc527854718dd0cde1ae8355122e304c4b6870f06aa0d740b3891700aa0d641a18747118e200c19b8b8692db0d741aa8929122e32341ae8167125201541ac8343051a1d043a18c6d149a2e142a38715118e200c19b476586ba0d54861849b09ee289c1e7835d06aa245c24d8765039225b2579c5450a9a29da061c0c300f914463b28510944f24a41ac889693ef1d7c3b48a26922f1dac3af858325ca165450749039df247123efc7771d0a1b1c75047778d961b1474547398e261c545bb45f99eaa05ea13acb950eed06ee481854b22d101563af873900aa245c1ac95c280ab1d941aa835d04ea16542fc858518462bcc3b5849b12da541c993821913ee01543ef84eb03752bce5cf8af3264d308e2fc858506aa0d7413a85950ebe1da423d8bf892db430c4b64bf98f4a) (q (ReplayFast.packedGroup 6 0x2a62a580d080af19842e28f3080a706d4118812d016602a402b80532b3908c693c94b511fd06d609680b30152015c02988fb05e6368a09ac673014d04ce2ab90fc825b04b493c890a82632264647412d825a0c74475412da2de247a078c6530cfe1b32075c2550e12448a068c4fd2509033e2e286150bc1031e24a914881870d4c0fc40bf8aae56a203ec71126f501ee1a38349142901ce239900680e319d41d9855d254d01be1d685211e421d6c3ae916680a3152c08284b0803b009400e907b231d013e8ab93f8809b07443c18370806b034409940138e461c7c63140078c462b1a002c03b04ca3e540708005000e01c41f5400584ca01bc7fa8007007656d40f8805307d23cfc7ca80ad261a001481f80130dc645bc33988d10c0a0fec0a184b90a49004e01d826503e256d4003806f1fea166c7ca80ad261a033c1f08f3f009e001481f828d0bde02fc057830b20b60fa402980130b220034028804d006a19f430585d525860b6c20780eb00e601ec03e81b501861f4c0a6812c8187110441b884f08d61b1475e95291d8501f67418de100fa39fa03dc2b501e101ce03995211d1e0f6c1478e9f04ba2b3a039ce851ce23ad46f6814d05ce06044a6404d80a6174c0dc4035809e01bc0f88265000e00ec7ca80ad261a166c00980512b6a3fd41f08f3f000a40fc82d800d0b220a34057830b07d2014c01a8605037100d62f781270c16332c2ea92c3081e03ac02680731cea3b3c74b80351bf101ce221952910663f0479a884b025a05347508e8b2bea3a9a026c12719963b4474d8dfb1cee00d60a68035030201ea009c03b04ca07c4ada800700de3fd42cd8f95015a4c3406783e11e7e013c002903f060e17bc057830b1f5e416c1f4805300260ab402680c71fb6030c1b2833f2a5e182c38485d5258603ac039800b081d01ce6638073099604d43ed87d308da3b42063c2812aa63e6a061cfdb06ca54bc3058ebf1d2e3b9c16d82a4809b01bc79f803b04ca07c4ada80071fea166c7ca80ad261a033c1f0804f000a40fc183905b00260ab414685ef015e0c2c7d783e900a619f430587090ba6175496180c305b60a2c005840f01d60d9402684cb00e7163c29f404d809a0f0c4198fc11e6a212c9318135026206d47358e5f1cc208c4732404d87aa013403987b70fa6031c9318ddc809b013475c8df51db23a4415a8447036a43421eaceb31d1a3b34152c25d250101ce427883d258237cc75b841f1191004e01d826503e256d4003806f1fea166c7ca80ad261a033c1f08f3f009e001481f828d0bde02fc057830b20b60fa4029875b054a19e4336873b00a23ce4aa38efb1b561dbc5de8029081e181407581110a4a132c039801302621f2c3e987b1106e0f0c75c8df51db2434c76543c388960f0a098d26319ae04d2009c44100260f0c41988351e6a21a4931813507aa06d472f401380261f4c9318131029a398a009c83d10520f546f58ead1d663adc20f801287ab110415a86c90d2101ce0268cc7026a1f4c7d5883708220f541e18ebf00e63aba208cee125d23b4a002c3e900a648e42e58d2b084e19a48d0875b0ece050c8cb84b90e7600121edc6c70d923a7a037c26500de22a21dfc7110e263382196c72311dd01f601a843b082e119c7ee807c865726dc62a8c4518f2321c527810510010b6633988d085ab1cc431081da8493147c2ab84c884673bd42634143a646455209ec1430279088e5e78c6106362aea037c00704ca07c401d806f019d0876391843881e31b2407882d9109906e638581b389461284014414f97a631dc18d8abe821727fc514831b1499013e027803b04ca3e54056930d000e56d40f88053019e01bc0798d45279600a2027c03b04ca3e54056930d01c2416c79f800703e2013c067806f22de1cfc7a2873b060e0f8477d875b0eba48e421b903f06aa0ab4a43833f29d2182a067c03b0446172c10e40a59baa0cb40528dd6809f013c028c03b04ca3e54056930d00a60144061c5cb258603d4afd4051807609947ca80ad261a001cada81f1043a1c2c03784a11779013e01d82651f2a02b498680e120b63ed400395b503e2014c02786090c0a0fac10e83fb1dea01bc1839419056604747ab8524809f01c4027803b04ca3e54056930d000e07c496b903f04460a341ac830923760142052c41f1ca1014601d82651f2a02b498680e1017e02bc82d8f3f1f6a56d40f88bbd0ba6392472a8e411bb638d47148e5d1c9e029401a81b308820ad43d7404f807609947ca80ad261a038405f80af20b63cfc7da800703e2014c03892d70c16013c81f82232bf6174c2ea92c3051a02940868050814b10446ea840f1c8a107c6eb4071807609947ca80ad261a001cada81f10c0e0f2c10e8bbd00df57ec18487692471014601d82651f2a02b498680e1017e02bc82d8f3f1f6a001c96b860b207e174c2ea804f001e033c371840f00a216449408c3b0c461894644404f9bb201bc02740518dc60f54233884b1f8202947218e3b2b6e38e2027ce311cae38f47258e251c8e0ad402881b30465003633c8144800f099401d95b503e2014c1f283db07ce00347da8f3f1f2a02b4986804f000e030c079941901ea172c3029299207e088c14681110e7e412420880712802394a038c0cf2802389c72d8e4d1c7e01c40d982b500a2042a067c7df1c5a) (ReplayFast.packedGroup 6 0x79c0e38dcb0ad656640798fa702fd37fe5258dce943b1d1c50e4dcf85aa1b426e6c311024e218a525c6d11b9a18845254dcd9bd61b4467ec62119fd27966e68cfd0a0a27926e6c50d0a02276a368cc751b9a1b446e786270a322afc6fec3cf27b21d8411c9485005201a402483ee928315bc4a04dfb8cca0a6a6fcc1110051373e63a8dcf1b9937de248816a9b9f189c55f86d11b9e37ce1b5837d09b637cc485804b1beb01acacc4def8a9e166a6e7c627157e373c3688def27dd0abe2a7871b0a3e458c8a682af01ea50642e994e89bdf153c11f8ddd06223bec0e681e3027e3e4c1ba80f32b320b3c184934707be1d7c1f085c09b9f373c63a86271bde2afa6f9d34f06da21a26f7cdeb27dd37b60b88f369bd7463c00e823f11d60c44a7a944c9bd31c6c24a89212a6e0ebc1d3839d00521c2c2e988048da31b4463a46b18d661ac405e46d18c4e2afc36893ef0c36463c47593d918e12bd638d8af520e5377e2a2854319211b4663a8ddf0da137966b081b89bc313a43854ddf9bbe189c55f4ddfa7de37346eec20f04120d4c38e823f06221fcc26c8d61071a183a6edc74323f135063a187451a813766639916b18f1375609c84d89b97375c11f806b06220dac85046d198ea189c55f8a451b9e31d46e593ef0412062c632823f062208246ea836b1bae4f6426c87f30686428403590c30e1e151c36888a505ae2264612c7451849375e1e686b1268d1b469ec823f0622079410487350e6256641688fa709b203cc07d81390fe605fc3b58525098e0f641d393470cfa1b442328c3a9bab1cd49f781e7a7b208fc10483111df6430c0e681e706ea3e4c1679599268e1e641f084d91ba303cc0bf4dcf98ea373630d8c709b9731d43138abf18ea186c9f7871d18e2174c11f87611b9350eca274dc781f20fb26e2d5850a9629c26e1c49d1abd370645b8ef922d536fe1078f43253a36f607a811c9b7710140304db9872e0404a9b46398a1618e26dbc67120251356249855709a9133e28984ce89ab483c28984d49b6715bc5b34db18f1e11fc2ac85c0943b0d1c50e4daf881a191a6d5c08d0ac206aa6d0c6711e25366613782c2906f1e4478946ab8ab220da354c6a90d5602f222bc6a924d2115c86a412980f204a2147c7ad0e36157c1474d958d2e1b7a147c357051d36463c483690ae60cda6c2c4931abd360e184820f03fe1dac42784c28b17155c3c48495229a54142b990ba883f170c0dc4413a63223f216ec2dd05c602f20e1c1c325790cc605780b903c505462c580bc814b02940a883311b0a104c20f8d829b1f36d40a88e5881b71ab406d4d89838e545a6c0d4572a2d35fe11b802881b7288447880bd01b6433a6bdc08f085d2856926857f142908ce03c8de680a7014c1194d6380a64c0a0dcc053037106ce02981b28287014c0a1492980a624a23eac0530fa92d0e0298b428183014c06047d780a61f5a3e7c0530f9d139602984e48f57014c3d54ba380a62e8a1fec05307f9097e029825e8297014c0a542b380a60aca510c0531441358602992c29abf014c9f542db80a60b6a1bdc05306f50a7e029829e837b014c0de4d5d80a646726adc05329a5012e029804a9aaf014c8334d4f80a657226a6c0532219351602991549a57014cab640d580a6035267cc0531c19335e02991349997014cab84cc780a6440a653c0532911070602981c0991f014c96d482d80a620b25dec05328a92ece029943696bf014c99f4b3d80a6508a50ac0532275260e0298cf888e3014c238495180a640324a6c053258924d60299230923f014c6d5490b80a6470a47fc053203123ee02990e491e3014c88048ef80a643c2475c05320f51ece02987b29193014c795488980a63c6205ec053017921a60298efc8053014c014484f80a63bd2061c71d018521362ad83572542096c211484b8bb24c8a41bc679014d20d624884fd263920ce2b99122905307240bd84a30bf10b1e2b99505281614ea128c6710d2e101c12882c7297d207634b8b3c902f014c1b68cf8901f1c741ad915a900f171439691048ffb42dc29d47e58c421d541cc86430de21bcc4c192ec816715241cc80b30de21bcc4c189348c87190c9a647df8a1605aa3edc66b2ac11f4e32d94d48f9708fc44447bb8cfa272219fc053212a1e0a13fc5d30d4e193a039c0532a0e05dc20386671e8e120c03981bd04fe192a03fc0532a0e05e489184070cce0cfc1fe864b0f66120c03f92aa8f6f1ebc19f95068f63118482847af8cd6101c032864b0ba642123b7d1232a9a1b2e38486c98aa6101c032952d0a751a4602981b329b600a231fc54f0ae61c2429b863f09b518c6385859d80a61ff22cdc0530ae618c426dc5732335136602993da89a3154c83144b180a607fc9ed85d9037111b6040835488d7199c5af44678d4e1e0a225c66d0ed90e462c184f084f309e42b0808d08960e1c1c890c08897014c1ab8029067e51e2223c0530a5a448413c81b28887174c353930f0c9111063388f22837f06fc0c981e288770e8426d443980a6044ca1944178f1e2eca208c2410c190f6e079813e86630cc46c043d59b2e057c71a43c382a205346d042e78dde1be48fa42b589221a4a156c8f10bd10a9633881d8851f456c211428189221362118c54f04b506d62a89140825b152437a40d1872e4572059c6610f75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181488b86e31b62074418488ff11eb08bc3ea4603858a090c0b4817d0912074405e42c582d2169c0be945b058a01d434e87f52b4218343b385859bf253a2270c07503a20f4e1b580bc858b05f41e786110c1e1a842c280bd09120c441e7813909c223d46b041698b4e04c40be873107a614940b484770d3e0f3457a84110c1505a62d3873107a614940be8131058a36c438e816904860904208806780ce56cc47a81b880cf05f409891170dc6182c1e580670e3a085401494190611019e1758067044105a60be85a70e620f4c6d88e0d02621494162871d02d23722033c71d0032005c0338d5d07e505a6350924d0e12175430183f107d623d482d803d1ac23e5433880df0dd21d74219816902f23e72706c17d1b620b1409883d30c1a1b8c1888e0d1fca04dc10a8d609c1b04fc47f822e8823181c30283f111ea57cc37142c582fa12246d8871d1c1a174ca08869528b60b142088363037208547874e0d9b6205f4244847b0b4e1cc41e98525249a04c47138e290486090466b8e2b2b66384c7ce95351c1a2ebc014853b1e061dacae24e0d80363832715c24104861c740be924d0262182c38583cb120a3e74715945f042a10e40c24e2b85d6242c29d4e0d870e3832714ce2702fa122430686a12879389e6d8817d091211ec2d3873107a6149492681310bae175466b8e1f0c0e18147098d61042a308c18484392b89387e18881cd211a3e4c7038e1b8ed251a2709c017209238367ca83ee9bd710e47b64cd786c20d8c05e43d382fa493409883d319ae02ec05c83749b8f416c1f64cd799ae05f46d88dc70c0a37a638e945c9b8f1c741e78241048643dc0c3860b00521c246d280bd0912019c6e34cd782fa04c41e983cf249a184430786a10e1236941ba43d39bd20f4c66b8af49bd30f3c87b8a9f0e3a0d4c9e58deb048200a46f483fb1e0657126f5c3cf21ee184430786a10e1235846d280bd0912019c0f34de9879e182c66bc30f1a6d169e098817d0f1e37a4706869d0d4236c47098e1b048256cc66b85a728f61c7434a8353123a37ac1fd4e1b9c2605f470686a10d3a386ca3d4e139b621c740be8e0d0d421a7c242878f1442387c3028e1302461dac7134e1382fa04c47068db11c26387c714878f0d3e1a842428a210e3a1a542d883fb026a3d646db84a10946103ca64853a9c5318143c7869f0d421214510871d06a6389e1848e25a832571248fc01b123d387e0be8e0d1b621e3c34f86a1090a288434e8e1b1f62048c3b58e1d8612442cae24e1b82fa37a46d883531c2b0d8c7054e138d3e1214707c7e9009616e266bc48519ae24bc1f883eb007a0e1c8cc4e0d82fa12140988417222e19cc6d88e0d26fe0c22706c17d082e12140988de9222e1b8c3398fe51b62382e1888e07827e03cc1844df9838e0c426facac90c4a31e26f5c531122937a624283cf0a320fc41f58cd711ea24bc01e90491b85377638485d51b9a130a477c78f11de02f480786e29b9b04646fc4c238ed2308a6d8c131153d34de384860709ed2e9e3c78671174d340621c918e92ff550426147e98f1e4b6424587e91a6d24be3c7867108fe007c2728db092171d9c3ae86e0826305f4098823f065706c457a86a10656161405e8ba31be90cae0d886a10ec21c2411f8af5079e43dc6d28cf9017a01a424481e780920fb2098c17d1bfe079c11f945b090a3734a3f8af50c5604c45c0931f125e0cac5bc897d121610841578a191bee2dda485cdff090a51fc11f8af50c561e3ca2d8a21084651ea195c4f906560abc485897f0a0a2e5a485c4fd0a162602315c2e505b1146e28d84fd0a0a274a195c55b11e21f32098c17d047e2bd46ff81e7090a51fc3c7945b0e621c3c680959905ca242c5d180bf06c60744a008c312b7618ac0919243065634843b3854102613406035943c95eb1a7c1e686108f9f4e6c05e41e79a02079c0be8af51b9a1f3c5bd4dcd847e377470383108f9f1c7c11f897d16f2443c5bb85650f9e28642a381d722f52bd66808b8715ea37ac7054d019a020c8c4d44d01a74a079c9e082fd02fa08fca2d856527de0c8c9d089a70caa1f3c4a58547069a23123e7cde90f9e556a67ec1731e712bd657a8d010a1a277a57ac50127c11f8e1fa88648da3125457a41e782fa37fc67e87e3047e1b447058dcd1bba0c440f381271482218c5214dcd96f237345bd4e0b970e293c6ee81e699fb0bf467e4e09a4e62412703c1cd1c073e4c1ba95990d4251fc1ef93468da305f43688dff9bae372c1b68ba32b311b466f5823f0da233f611f87310646507c4d58dcd13511b465bc8b7b1b9a2e1a22bc66708ad05f60be86d10c42076e30b8c7c82fb1b44310873103b605f43688cfd1b9f08fca7a8dd5062105f636886170c4231f40be8dce9a2f40fc6e44a4b8ae202f20bec6d10c42317c6ff823f02fa292c18881cd027e03cc07d92dc9497345c525823f0da218845c1871d0412377418881cd2bca174c0c58c0f1dee1d1c62884910fbd37feabd86d09a2f381c3684bc99792345a3f9d31b26a905f636886170c4205f463e42d58cc6241a0bec6d105aa37fc701871b047e1b4431089e502fa381c5c182091bba0c440f3836d038e57943e5856b041e07fc08887f30ed6014c1d394e89c0f18849d14e038e62149411f86d10c4227946ff817d03ca4e8c5c18ddd0622) (q (ReplayFast.packedGroup 6 0x1c6c249851512fe41ca14cc00507dd077649f882902fa01cc72287871c6e019c6388c4b18e61c8428385430e8a172432b81dd06ca3164604849105320d141a38b7d04122c6a14cc70f118e1a4c4138101231e2df20eec17d1c6e01cc3c38e4518e6195c2a1850700ce31c441481dd187626b414c832316fa0824475841b96360d1c60442998e8a1c3c3ab93ef0ffe0824475918f16363024080826f06660a6420d9114927f20a40be80731c8a38dc0338617127e313463d8c5b0a862ee461e84312776215a5dccc7b0e8a1e1cad086712ae619f47898365163a2ee445181ec9927150c2a28c92927f05f471b882900e655bc03386171c8a07741b68ba3189a31ec61e854305be24fc5bf820911d62d9e58e8347181524fe3c3834b068a2c7460586731c7a0d9c5b34321aa2a0c82479c67d11e520a6720893f00e605f471b80671c8a4e3c5be820906ca391c4144e41927e319449f8a4502fa01cc722893f2b0a1e1c71b8c4b18e6141c3a28e4118b2124432b810916fa08241b2837902d626b2084c34d02121a4a32bc6570df655cc61d4e41927e05f40398e451c6e019c1b6956f1746353c4d683231c822df20eec67103ba1e1c1b6956f174602f424186e8927f019c30b8c6700e6390c49f49d98a1a14044ec48298e3615446f4882929d1391e3c3847b2b4219c42ae83a70fee10dc35181b51f9a2e8a722c6670465390e38d861702fa1e1c71b80670e1e26bc523850d03ae0c8c5bf820906ca2c741bc8c0b0cc61d1ca7e85630f061a5c41492c8927f185c039817d1c6e019c0a9893e9c831c746f3cb472b89353e3b4890d03ba2d9e2448d4e968f3d44893493f8f0e26bc6268a4706462dfc38e820906ca2c741bc8c0b0cc61d1c6fb8c5b122e517448d8f512b8910b6331865516ad08ce3c386971c261b7a039c07318ca01cc63c842d04661c840398e3711ce26b428681e5148a151c0eb893f18b22cf62b2917a927f291428a909318764e3c5be82091636083c03c80951bcd239e9c794ef16f910b60398c6500e631e403988e727da26b46258c59064615945be893f148a10b48c7493f80a23d747b748eb8e3a4a74104820f03fe23ac21185d90285239e47380731c6e019c0be938f16fa1c741a98209041e07fc0a1893f2b8a12c4211493f82f204e47c2834106220d8c2088f4d23ca1b8a473c0732b7a01cc632823300e631e43908e3700ce05f438789ad1812312c191854316fa239c8c78113021a082458d83470e3a1d0ca2e84b10b8631cc37d868923f9239e6258543135a29140eb88e70ac645ea473c49b0e3a5174246831116ce13dc11d823707ba0f247ce85dd2b1e239c8b6866724a1123609c90c3168e5712119c07300ce31c2039c0670c2e320430b806700e6319a0c6c39d167901ce3a186171c6e019c38789af0a1a01cc626818d18b615941918b7f041253bc58e8a470cc6075c1a794fc831b019c30b89af0a1a38dc28a9093187a0c8c5bf820929de083c58e81e5148e02540eb823280e7019c30b89af031a01cc62d832316fe4a74216c10122ed01ce30b8e3700ce05f41918b7f0e3a4a74104820f03fe040458e82b30286198c2e18073127e4e5c2f34073872e0e6461e847b0ce2154c21680730a55063630b806718ce185c033818d091a32023f7c6632afd12363a186171c6e019c38789af181614343f78c5b0aca0c8c5bf820929de2c7452383790cc612323f7c9af0a1a1c3c28a9093092630f4330854506462dfc10494ef163a0794523807903ae53346f3846308ae02520c6c61700ce054c640818d0e86185c71b80670e1e26bc6058c5b189a0c8c2a1849116fe082458e8663068e241c0ac91f0831b1d0c30b8e3700ce05f44d78c0b189a150c0c68a4706462dfc104918f163a04044758663068e0ccc1cb8399187a11ec33887ee831b150c3a186171c6e019c38781d7064604141a48b7f04122c74331921f0eae0ccc2b187e10732063461e8167239514fe0d9853e9c7f153c3b64e3d8ce638ee47f86e89c6f019c71b8c710c3e2afa1bcc37906920d3c5854e39804e006c1104e378c2e18945604e318a9a3242477c4170ece121428c85b71a4a15dc4774c258e8e309222cd2c908b238aa717c549199d15b624d856c9c5b130c1f184c69c5712542a88e2991fa03d429e4a998caa2a62713c0ab268936c633386950dbd04c638492dc80cf36c40338e270261384e1b6836b082104c60338de91c26019c38d813102fa1c242eb8e290fea1d9c33984c7045e3572714c7090baa174c71483af074e358491b92dd0aa214f489781791ed138a62a884c69c2736c40338e131c4f04640888d611bd1384e033817d249a1c6c24a92c910ca15446f484c7039244bc2e983af074e25340e3931917ee3e1a706c7510bce2cea6f4c71b092a1c2a538ca71098d34ae2ea8ddd198b3734538c76b06111386242847709c11816502862514e1115e1d7845707e5180e38d85a7909e1c2a01cc3af07e600e4264445780721312208c477091202f2162d4a311b105a66628cce80cf04c40be816900ce02ec05784770d3e0f346958457222e1b8c30592b90e1217543fa8a9f28f60c2496a80f50fa9019e2d387310c0a14941628241048604c40be86030822507438e806689c312242704605826218146f48a9e8c0b180c1628169026205f438487050baa) (ReplayFast.packedGroup 6 0x16f43ca856306a617eca23853311e62b8c12b81a50a9656b42a6882e84af320430f8ac8834b1de446c8853034a35f40ad826112c5069657084b504ae17d456a40ff8a324862018c1370621003e028866f074a08040e0801700620eb4427800f021e54da007c051006219bc1d283ad0422083442381c1002e0804427800f101e04e40e38137098e1d743b5891517f200c4028866f074a070400b8201109e0eb40078211101e131409b83e92ad21042007c05100620eb433783a503822eac01280a9001e0c4413180050dc658841f6400f806201441d2866f038200941d680a9108e1cc40078baf09c22192054c5511ba500c602883a5041a02a402883a50c5219bc0e08025002e1cc400780ff0a4a0ccc0e380f3026e216c0188037216a069242dc48922a25032199c73101fe149431483a500a219bc05483330b9a216c1b1836108221f5c0358269037a1b8a42dc66f038200942928943288e54546f694470b9a04f4292866f040207040128d01020203dc42d90c707e20a0c03586490d3206f403a943e90b70e5c24483e52ad24c6c0a580ed208a25f44d389ab0a86216a018c6dd07e202bca0b962100610cce028866f074a07040128731001e201405440ff815201441d2866f0382009400b82010e62003c19980fe8b7f1c642e691268063552c049803086671c6421185cd1a8903fe33781c102720c4400b8f85093e08047d885bf05060dd477d947b1b4a1d8c049837b07ba445caa5875d035502a61d28051041a1cd402883a504221cc407f862900a219bc1d281c1001e1cc42928017012a079401280a9125e2efa054c421023e1cc429281e514a6507c5df95c30e8605fc0b38943072e251c5bb80a90cca2bba054c70f115a215419980a9020a26024a3c3231659250ea40906a81ff01441d2821100a219bc1d281c10272047c24f80ff17ee16fa435cc350cca2c52314c0510cde0e940e085d1802e080426fc7190b9606e21d2c0510cde099426f94ab0ba20e9454f8dcd0436085c43586288faf1b741f880af08161f5a49fd1e72856192226fc051153e19bc10d820711ce00945d98a9f00a2085c10d8731001e025413281e511d61494337820711ce137c479817d125f071c6e848f38f02251c30f895691d701443378a9f0436081c473826503b918a6314817c91cf24d46a685ec90af0094402482f8c3e2b2a414c71901991eae123942b1285137e0a9861f0f56137c28689648f57141c9f144df99a2187c569426580a21c642e5866f24720ec454f82070371063e60c85011835016602c93e4801f19bc1d48b9f08f6211c007820d0426070442b882f2b72063c1f983eb04ca520ca8a418f875219bc23d8b9f108e003c109820d0a52215c41795b90f56070438487190a4a20a426f90f70a66063a26fc4df2635215e337800a801f14a42e885cf0e120ea4423847b173e19bc00788890436085c005905b105e0fcc3d58439105205c407f482f811e3e9c66c400f8a521c241d4847b173e1c64066882f10520fcc82d800f16d920a64148524905f01c43d5880e905314a42e787090e3204e4271882f26e5203e079804502351f7638c8d4d1aba4a223c0c32513fd18a63378d4d01e604dc94e83090ebe18a477d8e1f17f118a6a158c22885b22242e78b5e83bb04e40be418f83a23e14188806728f6098c48691d882fb22a418840738fba163a033c48308e602f2028c17d00ce38dc039818f1c8a56bc0ee848506da2e8c6a786e3198e01ac36e8051085a1e0440b442d8a3e12143ac842d27dd0146039818f02fa01442b9881680a301cc033818f02fa077471b8e4500a110b6ae2830902673d44a0c40518c56185c21684850f1e26bc62d8c7b00a231342b9813280a3171c58e8a4700a2215c44987e9187a18a40e9934e8fd32e9c33888f3144d07760c7807302fa0db466585790a321fa20c7c18f101e239c0ee480f831e019c0ee94ef0c2e0b2e4d7832316fd07760c780731c6e019c0be85570f1e121405f851f1a4a0cc45d18485017e234437182ef2b35063e0be80730f1e019c0ee818f0ab60b2c414880e91b71a640de8575144120d66558d3d1959203e63c8c71189630ec62c854927de0d6c407883518e6236c69e482982fa01cc0c781dd27de195e338878f1e25063e0ee817d00e638dc3158067031e195c3988c791896291458d9401135a30ec62c8743069e19946fb46578ce202c42038a26831f07740be80731c6e18ac28c892f031d18b69f98ca70b6d063e3878c791896291458d89ad18761d0c2a58105069e199403c87570fc218b40c741dd8cae05f4033807303ba0b2c2ad86170f1e31344d78c3d18b60c8c1cc809d16fe215c407887d236231ea32bc17d00e619c43c7806703ba185c4d783231e262dfa165c55b090a1e3cabb429389222402147c54914ad077630b817d00e638dc3158067190231345238b1d0e86198c1a781dd18b613f46fb89ae83bb019c30b817d00e638dc3158b1d069e198c2a58519125e26bc61e850b020a0e6419940b18f1e2e9c338847f0162289a039c07318ca019c039861718cd01ce414817d00e639143c3806703ba53bc147865727de1e1c3d68617085a31ec3c387ad0abe1c3c5bf8b1d1816316c1a282f90e460a4c2a28c3d092a11ec33883a7054a0b2c26342938b8e1d1491782928caf1e1c3d694ef0abe))) (q (ReplayFast.packedGroup 6 0xde414b48f586a64a7422e8f4301ea1a8411e911909b10a5e61882970e6a003c387829b118e200c4468af505362f145e88bd317ae2bfc2e3826f0c6e19f43718463299a262214bc07516da003c170845d06f2003c5b6807505c2117461882d10e1e0a6c47a88c71166200c0d3829715eb0c74556c9b112e6027c4cd429785362f4c57f8bc517ae171c1379131052e0fd403c894517952aa65548b030caa2c12554c6590cc62ffa47ac00f05c2117461887350e1e0a6c47a8aa3863a269c4d589b112e648944cd48f5978a2f344c48bd715fe477c380816a8df7304c5ee8b252446321a22ec35308ba3d0a2cccc03013e313a1bbcc01013e30fa14dc5990df631ca03ac00f0e62042c5b6800f053601d43fa869d0ed23dd4308860d06120f2c2eb8dcc80eb0a6c5b6800f15522a5c47a8353253a3d0c117811917ee40fc5518af503920ddc03a86a11c12219247ac37911e92a5e38e84850a3e02fc2ab914d00723fd44a6c11107e612ec4a648f5955a328400787310e1e053c3128a97118e200c5e38aa685372db414d835315610a6e5548b6d0e3a003c1bc829b0fea1a743e3860d0ed21c242ea88f506110a6e5568df50e3e328400787310e1e053c3128a971132231c46c88030ee619f4371847b05362f1ea9f8a9304de2b0a14dcca1155e0a6c5484aa9801e2db45e38aa8952f198c54b4bc79fca4a741178f73008a35841608377166b1a743064ab1861208bc7194aa995522ab655282de9553003c398870f029e189455482fb1586477c5494aa98c4a003c5534aa586362ac244ac89516690b7e0078aa50c4a2f1a14dcaab069e1c3c554800f05be0a6c12e8aac9553003c5f18625155128be5158545145d32ae92681d1090a2854a7d4a2d88221b8a299c53317be153451645338a96152451545298a66152c2944a99ab0a37146674a9795322a5a548c00f160618945484ca18e861d149e98d409557003c5f5862515552abe0078bff0c4a2aba53dca7b0a9a32aa615c7470e8a30aa5fac7230e4a2fd2596c0791659324e18e89ae89ab15bc26a433f8a9e0cfa3f1c5630fc530b6715914c984747dc2eb8d2a983719e40ec4c1996420d2c5c14bf997b20c744d94bf78e3636125ddc56300292ee618e8aa696db003c4884b59963631cc1378c0896af0d3c58d4b2d820a0002575c7190cea1a32571cb21068e303a570c7470e8a30b2084c54b0211296e2a5854914b52b4e10384270b961c6424fc70b093e3572257c6f9095d2a8e1a98f4303924f5a54fc34f1525259e3c78db6925f358430648f3801e248a04ccb7b0a8a2dd2028c1f1048d003e04c800f04220142414c7470e8a2c3a351c57309b6153c0d990eb0a6d16e619885b8867f1c242b9896709b5003e414800f067d138e012906a867f138c497400f80a2003c04c866f0f0e0cfc351836d198e2e8c3cb48eb8f120db41b595af154602f21d1c3a32b1520a604c805109bf08fc2e5871928764f64314409989be02623ded4190239099604284328133026413247ab89f20fba0d7c041008a06ba04cc099001e014438c866f2b3e1e1c1b5833f0d462a7c9ad820704361eac3ee836d1c261ba43de83ed0bd650ea270c9630c3e26ba19fc7870dbe0cfc370409980a223ac41484e10132084449748eb80a21384007878706da55bc1b58ba30f2e02f2414c0510fae138604c8051105223ac27081dd83ba10b212bc8f304ad13865dd84e095971d1c3a28c0c9053014439885cb16be507204ccacb0132138e19189af0c3626ca0c1cff906da0dac43481830d71037e38480cc81332b2c00780510f0e0db4ab7836b017a10443cb82e901be138c1d8817d0e3204e46a6870b09d20262271d28907e60fb438484e310512b2e02885cb0ec24f52551cba30916454a550c583218926061d6898094af213c2604981a256125c4abc4990c5120be2a28fc30ff10ede1d680a8801f0edc02885f500a20edc108882f001e186c4ab8b7e801f01441db8211001d2596a3d8538801f003c5c1882f8646259441789570c3626ba4b2c051076e17d610982010b9a17d24abc3b7001e014411f8cfb24ee117ca9749478b7e146448289438cea070409c8db2920b42f44828940925f2e0c30d8b7e91e7194c32f8b5690b7324c650854919a120be00793a2901f203c66a8545192d203e2a193068b7f1c6442385bf040235723ebc5cb0ec118a610982010051180e95a85632a4d0ede00784df04cb09941db44df80a22a7c10d820709bd17d638c81b88a672b2c2a68a028a53152450044e19542186c55144c586121dac02943b7876e2b12038d58b00e212d63848719019a03cca2643b78c362b021d2c74515d50bae29286dc84cb189c30f8c7c84af352432c8b5881b3172c1db8602801f014406c8217001e03643158a9e81b30144007866f01b20704468878f090a1e9412b82650e320bac2e682631b910bae337802511a20ba420b84850f1e254c05c845b08c21f2440282ea86674ea45bb42eb83c6153c2de4265890a1e3c3378519093e16fc09c84f10aee254a12bc2e90cde07043e8823f006202f206cc0510cde003c38c8a9f01b206961ad913281b301443378265001e105c468878f090a1e94175942f0b9a037c7f28a9f16be1f5c27c8847073e5884294867d22ca153c3f38847072e19bc3c787a523ca0bac06f80d91eb2) (q (ReplayFast.packedGroup 6 0x29962c194ed22d913d623a84f51599138627085430a9629ca270ccd10a8e2992147c4e12b5a0a3a52cca9114ce152452c4a918a96153464a4a5b94b62a421d2c743074929de1e794ed2b1d29a653b8a690a8e335253bc5430a9629da566d0ff1ff113d624383cf0af23fe428c908d09e92abe5bf834d148d2ab6384911a9523325c2a68a688d77115435d4489a12615741d38945086e54546e3447788ee12242498a90955737341844aa9875e01142644077879e33e201cc03916da2aa410b8076955300e41048b6c954b0e1c84f453f87be0014308417782ee14fa54fc17703a214ea54bc1770a792a4628a80bd214216342784a6d842224423cbc2e90f2d002e337847b07521fdc7d3800a94c74dbc63248f38ada160c8384223844623ca52fc4850af255bc7fc85191c1d295637987250e422fb452a8be482d34c4c0b44a5592022ff2517c72117e926464c8850b17d1253608b912e813b027462d49379bbe38bc64f4923989a142c4d748f39c62298a270d5ad14c900e6270803904222db201cc0390c2d23be5ab8a448c2f003c4778617278d23be0078c9317a9239ea17939a864319c423d90930aba0e9c1908944918b54545b044e180721382302cdcd2539138600786050c3e2ee42704805953e27fa3e8cf4302f2047237dca47069e2c72302cac106362f521f2c1c900eb04941844039807201d4a778b6c873f0d1c603410b879e145424984d3225d01d6007810b2b3e01d4655807680eb042c92687f50ce201d43c6800f0e6600e40e8869d073e2e8c30283cb100a13641f2439f8216567c03b410b8072003c08587190cde0e7c37d9132873f042c213839f00722e7c03a800f0e66201444483e5862e0f365c48b990a922e2a085c0750072003c0858b6d0cae0f343e889b6879b01dc5b6800f11ea00e4085807716da195c242947f001e00e403a854107ca0cb43c78485079a28842b187d11e5e236440f8841955a26223e8c31d0f472f342a48bca8e6b32cc2a48ce287cb1e3c9f988ef0d3e23c2085c039001e108c0c3810b001e01d4399803908462a8a085c3e500ee00e423d871f084601d4007873115462f4c39a810b0a4a0b7c1cd83cb07d50b7e0ff8d008217042c33e877311b221e444782de8e6b2fec2a18bee87cb003c03a873107c91cce5e885450a862f7a380cc6f0a8631521f2c9190a862ec2010c56d09364c6c010407580ea0f9434e84da87cb00e403a855b0f1e003c1f287190cde1db437dc35b122118961cc870287cb003c01c807516da01dc32b848528fe1e3c47a83cd1442158c1f2809f063a0fde4cd834712e50f96690870f118a1bea1e6c69f079a0f9203bc00f07ee51ca03ac039001e108c03a8895007201d403b86250cde109c0e0839f1009042e1e782390215189601c8423001e1894551809e8c4b00e4211800f030e00e42118c3100ee348438788c71df21ccc5b6807503fe34042ea83cb2422182a0c3caa317b9042e1ad8187021501d601c8423001e01d43fa869d0f8e1da4306892305b60c2203ac039084623cc1ad8075084e0e7c5d946058c221b8c11e84108b0307440e684f487cb1b8c7b9861080ef00e43388b9f0fea01da16fc3cf05be0e5c8d842df88f619c4adc83ed07ea21049fc410b88720c2203bc423001e2a8c03b809f978a0d1c57f4077884630c423d800f0e1e2aa445981a7155219c45e98bc517ae2bfc13781ed126e19f41fa86e3242a0b4403b407580ea0c6c5528ab915862af49128a9280eb30c4007870f155e2a4416f8aab1552477c1a388ad0e021cd498e403996da1c7403a8541013e0f9408584850f1e147c05f914d007234940f1806b1299042e03a8b6d0a820f940858b6a8a6728bc2a3854d17c114a62948a6d0a92297a294c54b0a9a326a1f2c075001e09160a7831d1296152c4d3414f9452152c5e6409f80ea15045b6809f1756042c54b8b3b0c4a053c2a385451401053e59d86250c0a1534566410b8e3a19c423d83a7086e1e641f68495036a046404790b31ff5027e03a800f02162e7c04f410b80ea003c398810b029e152c3128ab88447152c2a48a54813f14cc18d852880eb2db403a82112b3e003c398810b0b02027c54f834f2671027e03a842707622db4337820711ce567c007809f04460d4c8af80f52539088e04f870f00ea2eac5cf8427072e1cd45b68211001e1cc456982230e860f9446c959f065a4844122409f80ea027c5b643e590a622649428b3e848b003c5b6807515a61f445cf8427073e103cacf866f082e1e8c2c7875d0ff9027e108800f0e622b4c1118427076219bc10388e7175602dc7f2824511a2027c33e8af50612243423183e51a0a368c55e4af58e6203cc7d7852503ca368c0768962813f19bc2e586112b561b8a03ac00f00ea027c92681d10d3a4e6c44a83670f1a02f244ad24d03a21a743e3836f0c220b04a7c947e8fd30c74514409f80ea2db40078af5013d0a5e28a84f2813f0a5c44a807516da003c3878a49141a28a43a288c71006027c47a8a34852f01d45b6800f15ea01d45b6800f11ea0a5a2ccc59916290a5e6188297090a003c38787e9063a1c3c14d88c710062ab23f4c29b1166069c463888d178a2f4c5eb8aff0b8e09bc3f491fb179619f403c92130dc52bd647a837889e70f3c11c891528ae13cc29884f4852f01d45b6800f11ea) (ReplayFast.packedGroup 6 0x1fd432886711315061e27c84f30279013612685ef00721cc40c389090d3a1e1c92688f90f8e0a1c026861106de161c2928eab1d620f2ca3f8eef2b421fac20783d70fda3ba476a883906fe232a0c3c731027a56f44bb88f90cc6061a071c03301c60a5c21182a508ba4a74350823d0232044449742a586a61e1c1528b6a852f038c2a094ef1329039e14d8a3081c700cc07380e3052e23d2073c0e300660a5c01c870f1862242427c89d701ce22cc366887d17ae0344922429780720a5c44a84230fea2b9c3288a30852f1c7427c84950fea248438587671bb9038e0198741052e038c484c29b00721b344048bdc852f23e41a9829691f31a743e392e68e8313e461140e789f2458c69040338e8208fc18881cd0066062c38e80391212373c703813f1b920d6c0118017004a03cc07d85c301ce266407f8bc911f231d2073c5411bba014c27c899f17921cdc45c887901ce31d24cfc3a715e5266616f8a6892131d0411f8311039a00cc0c5871d007224244cc8e0701fe37241a985c315c21c3c37a88b30e4621f42f18d069333373c3a049098e8208fc18881cd0066062c01c955b0bae373c703813f0ed60d4c00b80f31bba2b8402984f9072e1bd479987231a0d1d060198bf88c0b31ac2a18c508be3126c6af453f86a612366e78e0688ab334c2a38a66847337045eb419d9a5e150c678410b86b61c7438585d505b636046f684d881cf170c2ea85d70bc237340ce40e3a3ee17542eb8604806700e4398810b0472038c6e7823f0622073417e81c71c0e04fc3af876b06a60d6c00b80f31df6089c1ba8f9303c6023c1679599268e0f7c1f084751d6239ec7108e012a6600cc76240e388aa08e411f8dd706d60c440e6810b0e3a0bf401c87311b92071c703856b249e1c243af876b01e601acacc80e701c611d401795050a4900be73d8e211d4600bc6da447589f2170409e445584724f6408581b10ec2226c2eb8d01047e0c441b2848c851311541f642398a7e108c144810b00721cc411c84750be21d04582890916111d0601c8bd7065a1cc42f887371172223c5ee8bc51b322f4a23ac4750b7b0c744d84475865a00e4a018737116e3be44c98dd884730a2429f83cf08ea16f42a087310f220d6c1e782390e3a15b43b6867b154a37ac0b884d888eb0a24618810b031600e43878899030e1b34452851917ae11d423c8740851314fc211853f06b6042c38e8999133e1504519828915a61cca144c7310a4a00e409e82871d620a242a193c285132c54627826f18050a1e7a48289050e175c4ed499f831600e44cf855b1467416433d8a2b88f215ea4cfc731027a14946bc8a2a933315544c646b38d66269a4c9c72527b91f7e3878899117248f437a86f30e4a26645f987df146514fe08588410a7d26361e7849b14c921061a98dbe8b031464279453f8216091429f457b8f1215cc2bd934e8a7f1604618898d0216062c01c87310a7e11e43668bd70e820cb42f886f48e8300e438793d1072e4db45e946cd8e1e30c44638803063a210229fc70f031616046188899114a263408580390e62262c27c940108eb0f3c23a93f707d6118c366867d0a7d11d61e7803d209211d4556909e8b032634085818b00721cc43a0858108f215648568fe928021bd23a0c0390e8e1bbc37c87451472307431c899e8b0300e4398898b09f250043c485810ed61d024c6c10b031606ec4c981878e1e30c444c88b900722a8c4c6923d030d28c67f486f49327042c0c580390e1e2b2c44c88b9132628aca7984f9150528ae387889911721cc409e8fe90e6d264eade89930e6d262e38788ad10f6226445c87370de21bcc3928993179a06dc8f8898b020a28aa4c9c7250de62fac4c987df1461042ea77810b0e3a4a740ff820f02222bd64278d5e95cf07943a289691add042e085882990522d0c895482983fe19061d7839d1b9a213c96e45338e8e1d144148d69147201e460a410b83161c7401c870f1596042c11f8641062214540e68e072bca04fc3b587090222131c1cb83a707ce0f64135934705a219f491686cf167647ca085c039159614cc0c5810b1fd21bd42a0899596d60e9c0da88d502221362299c4f90a66190611f8311039a556c2eb86411c0e1dac6ee46418362226c3204533831607fc27c80d10a6513062a084c115ea1322299c4f9160614cc08589d68a671c3c586853315ce2fec2868994961b1c3c18e8b6b15ce26c2581c73d01422bd624b8dcc946f0d146054a1f943e2dfa508c4232b7d27869ba8b7c92c314645c846338c6628dc1a78b0c8c670d1c1a48a108c4f4ec45c1403996da003c01c86270c6627845dc896093c3084400780390c4218cc5e949d793ae27824a6c55f12992b4e16f8aa58baa0f2c1cd84a11cdd18ce01c86330c424f1230dc61b0c4231c2359c507265118ce5b682110072189ca3845bd8ade00822ddc57306fa1e248cd86b3144116e607383ec87c716f41f185ba89eb14642bc8acd09ea16e20edc1db18e9134e2b790bd0c6616e420740398072003c5ec831d007226ca085c4930a2a042c1e7876b09a60c22467c51f22ba458c24a88cf185a0e742074a918a2a19022c0c519079e3fe4167858109e60dba539cc4b0a9629124edc6b30c1903fe6528cc90a16276a01ed04901fe14641e78aa5007926462b18864931b2644283850d1319)))) (q (q (ReplayFast.packedGroup 6 0x2e0a366c4f922b919063a08507021516f633b81c08b031fec37a44f58dea13d461a8545189113d63878899046a152461c44d38a922ca21cfc26f18090c5e05786e6854b0e8c444410b873e2c6204fc49528864b22048c10b013e262404f80910a162f3415280910a1a141404f84f9179e2f442679093073a134a152c0910a16141404f84f9179e2f342c08910813f190418e83170b7a02444b989a70d66252c2cc86590a961e5439880912802244404f82a5003e1b3452f84f48f2b190418e894b062e269c2a585bd0b3200e49ab89ac8c830c7418b809100721cc4a0086b3082a26dc488809f003e248c10889ad253621dc77c8d3c862f0c5c4888211013d0c5e18e8039135a1e5432084cf21f60e5c4db924510ee0c6c18b8ef912c625f400f8d3d135d19062de831d012213e44888b4b0c82252c413854d22c62692413c03926ad1e562de831d12e6024427c8039135614044d49093134a1514421897d1696166406889708f27151c2a589c68b7b2444104809e812316f44c485bd01220c9455345bd8122027a26ac5cb23ed0ef66488465199d0a961a98207253a245410d8dbc8473388c1de89a6842704540878d4c829f4a3c5de805c813f0c6ca3840918b7a2f5c53682a50b7a027c04888270426244400f874517b2053c5ea87890e424e3411c8bdc84270a9404f8091104e135410985bd0072244400f870f145214fc5e58bd52b1222e492542138cde08043c7847f0ab2084c5138967174e0e8c3d282e908b600a45ca80bc89ab16f441380910f1e027c3a282a51222007c0a7caff17a614fc5ea879309aa053a048c09f0b7a00e44138911003e1d1457f8bd1145214fc5ea86590a8e024204fc5bd054a244400f809f0f2a209c8d98aff17b22f544648bc48f2b027c2ad891106b61e3c3ca85bd054a244404f878f21da2f3400f8bd50e422f4c01c86431b422f2a04fc911042216f44138423013e232c488801f0e8a2bfc5e88bcd17aa2f4c2a18792919724444a682a48b7b232c2de4831992a15146694133826604720abc83102ae273a46acb1518a2313415d8c02919729b446548d392e60c8c57748cba78a00e44c948c984de2f9a44ac78f11ce146424293f31a4a078a426c7871b4120e658983471801209e10489108d1715043c3956f1fa6294c3fb92e503922e8a2c6c787026910562ad8fd286ef48d420a80f082a316340a841a58e3a0692152c377145e00e439b88b9054a24441088bd710f24a6c5e942a586ee28bc01c87371172244418e89b1054a08449e2422b8b921a2c11547ad8f0e1eb23f4c7e91295206e8a38c648ff7284421047ed8e2a209a059c507016511261a584488c3f194c30f40cf8cb6033a3f5c78712351f7e3a28b808f8f154c46a47a381ca234a1d1c5cf07450efe38783be8f37196ca8446eb8e8a47ea15cc7110571149e2a98526856f198415b41978dd6065a11ac54304690a7e38e829e83371da40cd45fd8e3617f20f6c74503d90a7624d829c8c3f187c3cd44258a92206a1fbc66508490dde00f8910862725a432a9147062509163c7891c830f061c1a783471471061e58783491425007e00f8731048a08241bb83f709f2061c1bc858112ee1d041a38507180d160608b92a8830f13e400f83431b9e160439881868b03373c38e849323b2515c81e43f78412007c3aa834300720fdc21183d729de1e8a1fbc209048a007c6e7861086ef0824122801f06ee160487684230e82142c1fb45818412091400f834306f2373c2c043778412091400f8755068600e41bb837907ae43b43d1c7410422106c94d93dd10fe1bcc42c93108e832c541a38c0286ef09146e7801f041209141a18580848b007c1a1803904120ddc122464189e614142cc43778412108c00f834306ee184629f831d0b33252c1a789728a7f28a41a78afe89e72c5c1a78a4088b3252c1a4899a88834b7c602432d98d2313c8c08c5c848b0de41eb8441048a0cb2220c23f06120c44086944c865b0cb4108841a87af2c7c1a38c0c86ff2c541a78a3e86ef08fc70a432d9fd24f72152c87925350a6e51e834f16250a1e58f834f14910916398824529de5002122c24506924b7c282894a848b266c2828c04821726c418e8bd681cf154c4c640dd9c56103c05c812508b1030e4d58543134d01368028610808f4004019c0470771007e1048211003e00cc11f8311039a37fc29f8e02807b1904895401f80661c7402680dd007a030c50a801f1a420cb4073810b109a3c5a073c0390e861d149fa8d410a36190c65e401f809a00cc06e801e807b0374019804d0f1e00e400f8cab007a11fc5d38db728fe500c33e869f05a2039c14387a10ac628841224287807211fca01832d0e6e22e43fd8751050e2c941cb88e3088100f66188d2102160cb401c94030e6e22e440f803d0f45042e01c9403146100f62cc85490215007e3c783cf0a3212141f583f1007a01ac3388559003e349446440dd806601342ab878f0e3a53bc28f8485017e34940f180dd2736125485983f0852f1c74249920f107604446af428780720cb463c8a79190d042e1bb8b1281cf30c401c80e681c71e3c467404d81c6013408584230489042e026854101c600cc0dd83710d3a1f1c306870902150136398803301c601341a98187084600e4573828705361f7a143c731009a061c211803915ce) (q (ReplayFast.packedGroup 6 0xb5c15c8397167e38a41fa8c0718020fdc585458b8aae36442c5484b8e1e22e444c8747181120e62a8851513a91d0628f858a8dbf15cc31f86c88c7328d44cd86391805188660385431805042e310810b08361d04059883886cf15cc2a785b10d210c760bb836706390da60bb836786d20d9c34b86670f0e1b7a308c41107d50c76592831c83b30d4c08c8dcd0cd6076218ec61103fe2ee45fc884b063a2f445d58bd290970d4c4d589ad29e61404359884b13512ee6107929d06a61c742a081bb16d6418c2038111154601825d5c50d29e52c86590865f0cc631d2590cb210cb62c6a3bfc76f0efe1342527cc130692293a5cac26d02ce11120f1c78f090a147c2ab81e28edb1db45914b918b3a37a225ec9b5097a29321a7c67108f60e9ca724285816e0a1438642d58e8626d463b8a4d164631b463084bd069e0b525c5d253080e143a58fcce90a962a12240cc8509022c8a477c5630cfa03aa0dbc399273206da228cb1f08a1227e45c889f11de527c37d49018a922402026cfdb00992e26046839b001920362e3880c963f2c7c3c84b7d8756571a310cae30c42106a5aac39d1b9927e64fc89fb0d0227f2519ca3316c6196c5aa4b1d963a2c8a415c02b10560fb25b6c71d1ab92d863af8769222e2d5e9ae882baa2a588422f8027071e20ac4a94b53aa7248dc71441e39a4a078c2e04b4b8a3240f20bbc17706a60dc252bc11914ad2d0e59780289683170c54143c1a8ae0f049644b3f9686131a598cc2704de2d52595c5dd1f9502d61c680b526b5284e677874119ee33a48f18b4082ab284c0aa81631c690f86086820f15e50f7e1f083df0b812c9644082de963f0e6c335840508f256e258ec347182105de0bb837105be0824211888182e61554250840d0a7917fe2e285ff1102178a534d41723a506764998543198634a4534819c926724cc6738cec96270e2c16f4b0f85be1764129c25314c90b36166860f0d6a143c05d8a5a859b3c3c16680050c9a2c3635d83ec8d7b02b405786bc961317644154a5f88c23c6c35e82cd14bd0f5e3a083d7100220e2499ccf5126633c2582c74324b92c0e67a94f319c52bce38e84b0872b0e5437a4ae7a53e1cda570c65b0cc23102569c8ad26c60a4a552c6670d2a105a149ccef19760a4c68942c98cd642741648646951f01e454745b594ea13622d8c54f17850a6e44f88ef05361f941bf43958e8647ac1ca40a78b6a16c4053445d8a96314a11ecd1519e637dc546417782ee117411e8309042228c6107811d1ea207fc4cf4177841e07fc11e8371253a2a946de81d106824a7438e81770c8a1ef250aca550eba1cea3b6c34f14991b6e1cc8c5288bb0dc4107823d253a2a9410480b708ba1c742e987bc897b075c63643e9820a065a1cac2e719c5065e1738196847b07fc107823d007b213c01e423d847a2852125c5c5150508f63b6820f041207fc38e8371253a213c088823d07d209a43718631059e117211ec371253a12f425f820f03fe213c6e6876d04121c7451883ed0db609ac1258999047a0e54206845c8edb1db450ac1ff061237341ce915c8edb0c2425e84bf097214843c88515042208240ff871d142a1db46e68ad320c6117405b80bb0b1e100c4324ad38cf628c42ec8aad881a0e5250ac309097a12e40888521041e084410481ff0e3a373450a87910eda29d433d46df88221b7a553c18112952a9694e8dbd22bd2a8e1d084d895071c449e441d9874236ec0ec482b8cce20ac3234a75804a154420688fc85e302dc05582f094db1c742c18b4f03664494ac7484b8e3a212c5554a679a3234d467b84fb14cd28563e38028830f28540c34a698d06348a52dc283001102961e180a5196d14a61118a5b051e53642944a679aaa330467b88011a8d2996202909c8c9f17643274a5f87ce09aa52ad1750a71264e1e590010532183a29ac9930e8629549b494d90a69295665c80c9150914d668f8a81196214d446c4993951e264c660834f025128f61cc8cf2942b2a649ee8454942334dc50a482d8ada28444164a399472197c32e865b165528e651c8b530cca32ba51cc6610cc62cc2519c65f0cc6350a518c38f0e150cee1018d0080f701ec19d8a3a830f061c37a46078e3a1ef44c68606890726648fb44738dd21b842418473059e4234a7180bc944f174c50ad1271b8600a20afcdb502be363c9068ea28c67172c25a4187830e4f743194a139d46053472c41659b1e05940aa8d969423102405e49dba596273a004c0090c910b261648282939f167432443d5808a3cb438587d50b9e08821e1c3c307a9271e012801b0239267e38e81b8805b36d40168e00809f013c94d44ef8d0213ba4ccc5d50bae2aaa4cac26f0dd5264e4fe8d3503ae2a3a4c6c309008a3c92303c6070621262e2b2868327e11efe30a85c50f7d241628c89048f9b12143c787cd1a4a42aa40bc579102d25de8b18904923b0db42a783650ae6136c3fe845b081e0b1c012817a870b21e44479245262e4fe204fc495013e0e1429e491b8e421c8c62d49118ea24ad447283f52851242655092e511f3100c0b88028832f065c37a48f58e46140437a46b38d6614342858c4891e7415447948e38a862f42465ca550de9115622a85430a9629d2418c8310a92150c65148c9a30631ea1c8c49b0721210e27e86428f2b154c3b646e7a6a2) (ReplayFast.packedGroup 6 0x141318731106a0c2470d890d04e2212e2b383ee906b199c468852520d60fbc5848b13138d20760de86488df706cc5564271ac4207bea8a8b08818b3aac7008eb11d8a03140f7829104e10ee682483b91ab62c22370c2630dc1099e3fb82670db91b36188864f8476169a129c59d04a600a22d3cf9d12c9139e014840d07f911ae2ce8daf005108ce029866704660b5e0298091053305dc40e85890b0e2e8c235410b881a2c22029c10b09ce0b5c273829900a613e424983e103fe044438e8d5d0d990f86a6f83088533042c27380530e3a0f840ff820f0b4e3d442ee8389071e0a64a2744c38222046438e80292002295a1f0c0530216139c27c81ff041e1c741f0884f004a044466284c28c732a0c2e2892289e70dfc27e84f289cf1c740858053280607fc10781430e1213e4359856f06f50cde273833687ef005c07b813906f63e14a3d43958b3a050a14cc4f90531014e085839500a60b5e11f801f0ba6556a029c053253a0e540ff8dcd05ae042ca77800f1096062c1fb864f03161cdc45b8ef90c7231e437d87c50806264237dca7b106a34f42a68a7c87ef0fdc37886ef0e421c7c37d8a831a750fde39b889f07ed212e1ca8053107f4a74107811115e50fde40491eb18f1014e0ff839529de1c7437b8395092a083c0ff82d7021653bc0078a751b9a014ca83912321860c4411d947a80a715440298397229a125453a8a3916e214541fb87e7055a2cea16bc10b06ca0e54a77871d05ae07fc37bc551092a37a437b87fd8a5638a237bcde9036a3d446ae42d796420b5a300c6010bc50b5e107810b072a53bc0078551107237a416b8b910b86044459f8397018e0fdc706860190fa22fc48d873687ef07941bc83f7103635bc270c91b0de90f862ce870b2ab608dc427439582160e541ad83e1091b08fc18881cd09190f861ca81ff07c23404440846887c30e54300810b001e0e5427086f707c21ff491e924b1a751ff645c888f18ea302458d8c71057631ca3d7c1b312211d2641a873487c30f841ca46f7801e0f8431c864f8e421c7c64046398e6e4f7445c887911910f861f0918e8c03062c5878a3887ef0fdc37886ef0e422d9c54143f78e6e47ac45c887907ed1386085839503fe463c089810d06b61c7457986131236062c30084e08c27517429594ce8c03155400785290c0224242b5823b0d46298a300c67b2b4e24da294c737117221e420f85e289c3003c27088b924961cdc6388b6718561bc454144e190f218e41fbcae3083646dc5b3439582161c741ca823f003e174ca2e8dc8872b2c841ca431d8e3a101c0ff82c90e120c74891439587ee042c00784e106a64a74ae281ff020203dc07a89152a0e0a6c2948809072913861fb810b09c21804390871f19d6152c543460187ee042c00787371172223c27086010c26186c2a58a468c27042c00783f709c21cdc2ca8a728c03042c00783f709c21cdc53988b910f21804147840703fe178c2e182c88c03042c00787370b2b529445c44e186f2003c37b88090e4232021fbc10b0e3a0fdc11f8311003e1a9c0e685d30c263784af243f782160d94590810b07ee150427085950b060c24a9c95c489c3246c1fb874b0216003c39b88b9117e21e444384e109ea061a1b9c0f106e64ef2270c4e115321b7c11144e18e3a138426d863f0dbe19f46e4828f0452171430044e1a30613821fbc10b0e3a193c1fb945d0b2a160c2ed83092b8a083c6de95390e4b1d7453643f787ee042a379c4610a1d1a4e39093dc872b0e5458186ef0de61a4a37bc00f0e6e22e4387880911321d1c8f58c2885af0b5c27a464f86f2042c007870f0c7222e4925873718561bc4456887b0bc631c231cc00f0e1e21e444c86f70bc630921fbc379001e1c3c1fb924b0e6e1bc43778723115a340c43d85e287ef0de4007870f117222643a386ef07ed186e46a8c4e870b118c1c244f586da15cc26d854f06d643ac3fe431daa561eba16bc71d0c7e063e0ff81b8821705dc0c781ff0122042c1078366831f05dc0858091031e0ae62ad857326360b7c013801b0d21063e085818f09f237bc0bb418f82ee042c3a0810b02ee02441c88b2106f2063a0edc5591fa5063e0c781db02ee024436f8f171195063e0ed874b0df21bbc3a386388217024418e82b9031e2c3c51c810b05ae1acc27a4617a306313227ac1db0c36232c399885b0e4a492c1c5c4f511710b5e0bb86a70ba60b5c16f8613004e0e2c7a5864e831f024418e8177031e0e4635385d30c1a0b5e78782f50885063e048831d057205dc1c8818f05ae01640bb844f01210b5e590837903b606ec16b418f86f202443a487470dde1d2c53f844f031e0fde8f58c08831f063c27e8507183d0e46048831d06f20ae40bb8a3907ee294c1c884f90c36185c465461b8e8e1bbc53f8c031802190c60443918b0627541c8875d039a41c21fbc379147228bc529870f07ee1d1c44c88b900b21cdc0edc61b03b50fde6058c0f180630146008c090f72301a16bc6f50e421c945ea42b981220c742a882b9080e0b5c1d38b3e85af12542a881171c510ae6a778091063a05dc41c8091063a0de416b82b909f227944eb915d072e2dac1fb874700fa1fa64ec8c6687ef27dc60342d78ba637a215cc091063a0de451c84950aa21c3c5178bf90fd2185c39b88b9117621e441f8b6b1096))) (q (ReplayFast.packedGroup 6 0x31dc147c61518fd099e2bf836e84671d1c3a28c2e830f322463b848118fd05060a0813d030d04a60948b22844731dca008c7f18861efc6294129949a310c25e8128830f14946c640e98cca197c65f401f8412007a047c029056603cc27840538b1250fa00fc211003d00ae3ec8ba2803f014c015801f0cce1fd40bb8037847e516a015c2d700a600dc1b2802b06a607fc142929d1e8603d41078029011e026e1b081ff11ce2d542088cd708120f1c43283ed0f664f7a047c02b006e07fc23480370056210201bc053013600dc074805301361c74047918f021a13640b4c67108f60e6c93095b8811f03a4029809b0056023a0a9c71d0ed6379a047c1530ce21c7423d88e702d2023c38e822282d311ec00c83ab00d22df423083ec811f023c21b839b0e3a2d1c26c41538e3a2d1c48b95c481d3014c04d80372806014c04d867100560b5c074878f11a2105c17481531e2602c20a9c36d198d03a604d805308f619c401582d7001e1cc438e852516fa35e448d815311ce05a40f280e906263a8a0b4d18f021a13641cd83eb2a2a56e2074c379011e03a4270415388f619c43c387d904ce09c2074c54108aa2a6407493ce81c717740dc409b85ae026ca7780e30926014c0158d2106f2054c0c3816909f20f8408882271862003c14782330a82374c1ce84d884671c3c459887d04650a3e0f2881b16b239f2119c00f26ae460c4f8850d1a45061e2ab889482d353bc00781e50a2a3a8ca85881b12d21c7c4048a790a82568a071c053013600aca7780e305ae026c0b484f90056054c61894ef06f2348400789d70fd217140ff820f150613044278b5507c105a60a9802b05ae026ca77805301c61f9c00794ef06f234846188b6b0de9054e04d94ef10720b5c38e802b04e208dc04d94ef0ded026e01582d70e3a07fc1078187013605a48c781010466054c141864082a71c7416b802b03fe083c0c3809b02d2463c080823309f2014c0a982df0792400468e4153846613e46188d21001e054cade91830c7251746478877195220c41c7938b1df2158ca754233986234840078233064e0f5c20d4233801e08cc141d45d0a5642f2119cd21126e32a438f852882d30b5c04d802b030e30c41078d21001e014c38e837902d22254111c76b02660c220b4c16914a60fca0b4c32714b2088c349828e8137061c10781ff00560b5c007816928061f9c6188d210466026c20d42338fce348439b86f5117222dc4478ef9013631c439a87490a921ebc66e409b8e6e22e4429887927ba460c6868cb5013633920b4c05305ae003c0158d21030e30c41bc816904660c24ae289c701ee153c5a942338f1e1da43b5823282d31f9c3878a53006222cc0b4887d26ae460c68688f51a45061e0ff802b0e3a0a0c3098186864f0c9c37a446187922caa0c3c02b05ae003c80885330e3a0a0c5a3805306f2348434595c50ed60ee40c383f382a6092cade43b9890a42b20c3d0110a6634841bc8187064f1bc43908a8318e10a0e16b820f03fe00ac02987310e3a0a0c8c7810d04e2011c175c0b5000a0b8642583ec850700ac16b800f202214cc029873105c204f414142e1841e1c74242813304e20c24131890c85070de46908a53030e1bc439187211506340a138c56b1ea23722119c417090a254c1988461024507dea2e852b053907be0d985a68063294c37a402b83fe00ac018929d03de53bc0ec41ef805600c4107929d06a62c940d2d5c5012736f407b9506806300ac0298031006f53bc19040318056014c16b802d161e149a016c47b041e07fc184890d222e0ba41318253006206f2015c20f03fe08cc029866705ae024c0af802b109e00b41a9929d1b9a07dc0888270805b00aca7781ff041e213c049802d04d600dc062c1110b6900de42784c507ce0f82016c05300560b5c119809302be083c0ff866705c209a4754802d0222273c5aa86d7105500b642783090ed6169a015c2d70126057c062929d06a6083c0298667001e1cc417e802b11a200b4292813d006e38045928dbd131a079473d8155154e3a8a015c1ff0cce1c74134802b006641246ad85d9138e191ca3586990db20baa015c2690cce06941f783f320d654541c7802b0c8d069629285670f1e069420b935d138e58820afc20f03fe1c740a183110bb23752062c05303fe083c1dc809304660b5c007873102be07bc0ff86670c5e1b0412688d1106a0a0c09e80371e9603120f7c2690cce0a0c1f781ef20d50a0e29285670f1e2d5c20b415f8466014c0ff820f0772024c16b800f0e62463c184901102be199c31786c1049a234470d8525027a1a6c14180c482bf3aa4134875f0cce2d84415856709c6273a049c20f03fe08cc02986670126213c0af8353253a07dc55581110bb247dc138c6670aa211ac348840d152e1a642c7415f8126014c7878263041e07fc427815f06121dac716890c82bf04442734093800a098c16b823b041e07fc0298667001e1cc438e82fd04e20d4c94e802d0286167407a834106c63d34516402d861609344688525027a0c5c049815f005a0c9c3d4427180a6098c3b1890d060e1c7410782d703fe09c40a185d90e1208ec26c84110272538a3b1c71d041e0b5c0ff823304e2050c2ec87091e1e098c11d805305be0f7618495c5131a0fdca3d837509ee0f743b186e284e3014c0ff820f0772) (q (ReplayFast.packedGroup 6 0x314473878f090a16dc69280a504d2355c37140a5a80e1b72051c02b0ab61c7404a809b02ee0844a77918f03fe043408980a3090a0294085826903661b8c16785a6821702d417040a591ce156c01983871ab60f9c12c85372ad2292a051c02b231e040400f94ef0422088a04dc2091e8a0254015801f0e3a2c7404d810b06d608448c794ef008e044c0868c9903fe028c052836d2ade0b7c20880bd07924c52085c01f0422026c0928c99163a0254051810b00561e1c479412582162534015410b8422026c00f809504662c7468d802b18ee1c44a778c99027a0c9a04dc09500560d6c38e855b2b4e026c108918f29de011c33d8113021a07fc1dc80a585d609c204dc71d00560d6cad38095042219ec242857a812b00ac38e8095231e044c08681ff07290256015801f0e3a026c0528095041208448c78113021a07fc2ce82df02160404054873b008e2cbc05a875b059a191a054ca391866326458e82d6812b00ac1ad871d012a1e1c3339184812b0844052809b003e3d1404a40a5813600ac1ad801f0e3a156c12d80a9041208448c78101022604340ff82df0b3a148c0d982590d2210341ed85712b26143c0cc81930eb6049437d83df0ac604cc27c85a9014a0e3a092d51d0ac60494099c5c101da118c4fe89f313de1dc44fd412594be0bc4787898481530ae4015409ba9de00ae0158353253a082410781251e8636f404d871d03fe08440928b471aba02a2092c02b024a05dc107871d03fe026c0a1929d02020824808821106a6007c0af84b104c604440bc93430682294c0f2826d1e9a1914827875d12161cec51c83bf131e14d4644409b80560d4c10481331e86083c94e8dbd00560d4c10481331e8605e426c812502ee0d8c94e8829013600ac2a883530412049410881ff253a19ecaa2879103c714842614133826645bc38e802b06a608c4108801f0412286c0f1929c826704940bb802b041e07fc0d9871d03de04cc258817906c6285209bc75d14a904ce0f78133026d07be099802b04224a7400f8523018904ce41f802a824b00ac1078211253a1c7409281ef0266160c10781ff0e3a12c40bc83f283df3d14092802b0412083c94e83530fa200ac0f7836506d107be015820f03fe0d9c0928137803e084404a4125805607fc1a9871d0aa22aac7a2812524c22a82092c82900560d94104801f20224a743f88140818b0404111402b803e00ac0bb820906f207dc6198137093607bc08080c50ed615042a88211131a0dbc1868a1b04c63e1478783dd05ad0316015817703ee04dc0f7871d09360a749308125018a193c1b741f782ee1cec39f875d0ebe14844c695c506120c4407b864e826f007c10481f70422286c2a781e3026d07de09b871d083607fc108820f03ed0496714840f246e02e40928538883700ac1048211026e03141df801f14ba286c0808c3306f21c7418382d704b6323409e82d487cb14e40e78a54826f00ac09b801f0412115209bc01f02ee0c243b584951b06131c96e83e7073a079426c813707c3362c4da4137a18604dc52a41f783661ff40dc40c5892a03120a9c71d061a054c0fb41ef8e3a517424d83090ed607fc10881ef168e14ac47e41ef82ee0c243b5820f03fe057c11d81ee86df05dc188830713190b5e1df88b310fa31dc16b95b1236e0dba1c9c71120bd0bc613582f11f2504a611b823b14b500ae104802b025255bc3f585830936245c1f2958f239a0e4ca9a412984223d141f0801f083655440808a390251106e0158409922e0c221f0c02b21f615e428c8fd30ed60c24ae2898d01ee13c21ebcd0f19d232e42188d26878f342467091811a3d0dbe51e8cbe85af2334459885910fa179c37e85c5096633a2051c3bf0466348446388b3111a21f405183d72b6246dc6a88cbf23d233ca051cd3f1a8634e416b80a2864f2b4c36d8c4285af2cc469f429988b61e0a04acc8918ee31fc6218c6118da1ee4629402b9e8a0a64015891d012a007c16b431781ba2cbc71540958532082400f871d03fe084480886f7083500ae7a2802b0532007c04a82d78412346c0f1c1012aa204a20a0c36f1369025601582990a9e15cca9c8095138e136204ac789119d00ae7a2820906f20a6400f823303c60794580802b027a084463b83c7064e1e6404a8017028100ae00f82091a3608cc24a8551036a0e5c04f81ff0422083c16b8e2d073a0c240148769121a05d401541e384120a6400f8789119e1152035c31700d6078a0aac15513690a667a283e10812084421b87870d2e199c18382990dc2387221bc101086d0f867a283e088c30cfc0dc43e1803e0824808840907c1115680883e08813102408881191721102610884950aa20c243b4875f1c5a365438e84950e16170c0da914d14ea083c1f38f45003e2dc458081e5072e154410489b51b16430c29e840907ea1d1c60b8b11184e28ec03c880a886f007c111441b9e8a0f82204c20904220c243b58379003e2cfc644839718ee01f463f43f38e4a2f0a1f0c32713690f1e4cb89a105f60f1a1ebc5e7236217146a542d798ee0b5c79943c7932e27044f989dd13a21cbc2e284910c490e3e4fd89c113e627443df89ee86df07945918a4d17b6310c63084bd00f229ba18bc1e30a3e0c5a111c22319110c9e5918a4d18862cb4629412983ca2c043b6812886270e5c89542d79912) (ReplayFast.packedGroup 6 0x95401f8140806701844e3801b0ae616c426c4021a53a006e015801b1b9e05dc015801b0936160c010891700be01d407389c704220f3c53b803309ee4b341f69553175d01d6241802a804305dc2c1802b05be0f44010405f803610240bb402d8e3a2d04385401b8056006c39d875f0f0a05dc11f831106120076079944e803700ac016801b02ee08fc18881cd027e071c70584a30ed6295200dc01b005608fc18881cd0422007c1048b1d06d600b438e813f2bca071c70583db003a174c3b58233142e53a406383bf0a4a31dc03188ad10f601d46e589512bed006e015871d00be0b7c013801b0baa06e202fc20900bd026e07689b480eb1c740ff820f083e179a02fc02b0136493402f878d0fea162438485d50ece1da494580750a79026e00f802d014a314c38980631646322432f8095013608cc45981a7190a084463b85c7182209bc37593570d8e0a52052d4ef005a0294030c11102320182052c1e5003e45340da83c107ce0f8204dc391005500b62a7809b005600b411f8311039a084400f8209163a1c746e4944f1c16071c1ed87090b86174ca74801d0ed21d7ca8295930a7208cc7c983f50ac611cc50b8c8d190a09d44fc86811ee208f204dc02d005608fc18881cd0e3a3724049c3db026100b60168a2b02ed0186015871d03fe2bd2016c02b02ee0184049802c812b29341a48c1081271e24353956308ce09dc1334061805605dc1c8802d8f120df4016405fa49a1a7417a860c805b15cc2a78a0f058d00ae016873f005a1474016871d01264a74104805f06ca00ac16f810d20020e3459780948057024c02f8365041e07fc104929d06a600ac38e80a500c23d0c14280f50aa602d40d984031aba026c29b406180c2024c94e820f06a60694015406180be024c030929c812700b40158093231e044c0ff852305be3d1439d875b01950186016820900561c740888119289e08dc39d873f097e018205ac2110e3a07fc10780e2812700b404981f6814b148c01640939e8a00b202fc02d1e8a05da016c71d005a08240ff820f00be050c049801d0b3a108a049c02d06a6083c0ff871d00be050c18482110056024c2ee9093138d028e2388f2680bf00b402f820900561c74052867101464e2416f84232576101434c86d5242a020c66b40a5805a017c104802b0e3a028c16f836508a2108a051c02b005a0d4c02f81ff061208240498553041e06cc7a180f509b2100c29b828506ca271c551803d0137389ca318d7a812700b41a98209041e07fc184802b03b2024c08e405f805600b41a9871d02ee017c3c386710f29017e104802d0136017c211409b8412028c02f802d06a6026c4e3830d122a05e426c40a3803e017c10880c50145026e94e802c80bf1c74015802d06a61dfc0bb402d80561c7401680a503fe017c0b48d0080bf026c05a805f0422082400f8c530216061c2a18d311a3e34d4a6c8d268217026c10881ff014a1c7414140b5805600b4052856103fe083c48440a5805600b400f80a50412463c1088113021a07fc12980b50ce2195c16f80cb8ac206cc20190e1281e506c0cc9463242902d66448b2318ee323463f8c11190a46dc137915705850296104871d005a02948c7810d022607fc05a809b042209c4002836b0056213402f86a30a4a35741f740a98a4a0fba052c01f013600ac016884d00be02946298101163a28ac644813d164602a4058c54318d902968c7802c813700b40158209161d017ea77802d80561c7410480cb013600b410881ff041e017c51883088137032c052809b0412007c015802d042202c409e83bf00c60b54646402d819600b4293802a805b00ac052809b02ee082401640cb841204cc052c0a502160494065821102a5049604d801f019616bc10480a50216084410783bf030e1504646886716a20de4629811d030a54e4714856307ea2c1458f854b14462a22085c0a5005607fc18387c7155502960658209003e08440528125030d032e104831d0055029601583a70149026e015809b0f0e032c015809b0e3a08440ff820f0215017e5a3805e8217094408541c3965e10d20afc6972b4104ce190802a8137082404d405f8ed61da40a1802904a614ac1c4805e824b1174526410b8f8e038a030cb4300c102962ae8b3e813700ac38e8211013607fc052409b803e084451983790136042c09e8a4d136a31846088c530e8e37da085c02b03fe1f1c6e680c6813700ac3c484790ae61b7c04d40c5917a00aa054c2330cbe1c4c463888d056a343c61082bb1a25029622787c7093642c204dd34f0662026a051c42b030d026e17786b9038502568b7944f084600142ec873b0eb6143c144864680570254104802b03fe11a40158b25012b025439f871d00560d6c04d8177041208448c794ef022604340ff80950a3a513c11d80050e761d7402380b507da45447ce8fb10355025604a809b02ee082401581ff231e044c08082111a4253bc618801f0e3a2c744da83bf0146241464c80a911ce226446c80a505be0acc1e4837b0ac6289402383eb08c6284c2848ff0814b1554647945d24c220b4a74942d04760fe418840a38056026ca778211077e025400f8209163a07fc8c781130202348461880a31932299c44c88cd118e06cc46c8859111a15541e383d7190a180c47240a3803e025404d802b042253bc8c7855b0146))))) (q (q (q (ReplayFast.packedGroup 6 0x80c2c68fb7034623fca7040478e3a05ec0058117007e04bc023801b019a0dac028836d021a513c1888113014a13742748610819b00fc005801b025e05ec38e81510406036c21c84a10c26033402983da82a31c74097800b02f6045c0238113031604bc06d800b06b61c74ad3867b042a080c230412f807e002c0bd810d040e085c00d871d085a0f542b5812f07b6091a06dc00b02a20d6c00d871d02f6043408980db0ac219ac83181530406023419d8d5d0385054e3be805e81b7002c0bd8113022e043401f815101b61c7402381530317006c71c80a509361494104417ba31e002a0a8c71d0436081c098c5cd0371036e1ad801b0e3a156cad3866d0cd208bc06d8113207e0294188944f09ba166a06dc36d0f1215cc26d86af01b503860988ac68153080c01cc1b3053d002e01f8365015200fc00580e102a2085401c835902f60474303858321ed05ee120871d02f5054600580e1015200e40a8801b26fd05ee9e58dcc82a31c742e584d504361ef2054c0a906b200fc70e800b01c202a4101871d27963734a2f80a881c3006c45480e0821747dc2ed8dcc81c300e4005803f0e3a02a41ac80450406085c188836b027226348fb859d0bba0e3480084930a2a0dec1f783eb01c20542054c039001600fc00d871d060e0c4409c898d09260f5203dd431062100e6204800b807e0d94005803f0e3a00e403d8307008a04743de8607131a03dc2e985cb062202941b6836b000a02a433c868d0a4a25441f840a9938e212448e80a880f7002c01c830d0036512c005801b007e1c7403d80f701e6033203dc56b007d00e638e800b00f6247c062803880f7002c088803f00361c740bd810b00f505ee0058111007e006c38e84b900f715ac0668051016e0f6a01cc71d007e002c01c891f00f61c246e682411b9101ee01c800b0232044414f40398072002c08c81110e3a042c39e807a8217046424b84bb041d00e6005811902221c7425c803912422bd201cc00b097200e408c80a580361c74840407b8c620c5a01cc03f0e3a002c25c870b003612d2005c03f06ca517c01c800b0f0e4e9c129400b807209a4005870903de00fc00d82ed047602943ed817b0142128c0ff81f700f604f40c581e506f205fc142800f0466042c11ec623151907de00d803f00161c240bd871d0082345a0bdc0a5173e00e2052c23b03ca006c1bc803904d2002c38481ef014a04f412f8adf1d46206c032818b12d2171c9ab860100c504ce007895c814b09a40508039a8be07bc005825304e209a4384803f0e3a0de412f8039249a14c41b695e5051208ec0f28a53027a2cd400290111b1a05fc4ae8955104e256201cc25f03de002c129827104d200fc00d82890476079409e9011045e00e40bf807b86da05ea01cc13d14a60de40fb807b00720c94099407b827a294c69082330216029403d823c851300fc005825f04d21c2400d871d061237243b5903f0092132212fc25f00150826835803b04110a167628eb11c0205fc1488a0c84ff006c38e88a91b9109d633788d084d3002c11d826884e3110c297827e8477517c129837d007e0dac0058709003609c4117827506da1c741848dc901f208ea13ac25303de00fc48e8573088509c61298b9f04a607bc138891d007d09c635394b884d312542924253a8be094c01f801b04cf08bc131c8a9289d094e005803f0e3a1c241b695e5040e091e384801b0e3a37247c2824684470dac238400ba8be00fc005822304c61c74490801b0442012412942638446002c38e801b1e5a517c71c82210076012483542538e3a248400d8221007608bc184856b057e14441f742238e3a1c2c1118525067e00fc111852506da1e24005801b0d5608bc0bd9504847711e43b4814511f64d3a108c01b0e3a0842111ca710e3a3cb4005801b075e51b2108c3fb2855002e38e870b0016173c8d085eb0436083e835820980361c747ca80af01c24d9a0ffc13d03ca2b1c94080391d45002e0058525075a29c2005c71d007e1c2c2e691a1123a002c27a41efa8be07ba0fbc45912ba2554a79895a83df00fc1b2803f0e3a3c3ca9581d98e1237220d3c54f1fa5063e0c7861d197e01e45b1418f997201e45ad418794122b4403c8a9c830b51d418c4131826232220bbcf2d2161054e1ad871d040608542aa866d02a6461206bc2bd01ad05a635786ad0179054e348877b08d505062a28543164d04fe56b8ce10c4633ca019c0331a7d03a601d8da2807f006c18c9335007d01ee03d865b01d22822099ca07140a280c0598a0082630b4c59140a59a7e02941494007800e3222092d15d16aa4532085c06319c22a0468489ef020a0ad2074c5c70c462a0a073c26f03d9038e43485c08197101c2a995070a761c243bd825480af0e6402b40c586b2080c55540b5aa2a0faa052cd131a5a13ec6774075840e1f7200fc01f1536199456740619fea0f147ca400b8f0e002a02fc22f13b500fe00d94728067352c30c8ae880571874542402181d22ccc32e8b62803f197c32e8a94803700ac00d8353091a05dc7a2871d0056006c0bb801f27960d4c2c1802106824b94ac792bf0eba2d3a010c177003e126c2c1802b28ae3f4200fc02b0e3a008400f82db0226063a00fc20900420184186801b06a6083c00f8dbd1229007e00f802b02ee00840308033061a540c2e986a7133e) (q (ReplayFast.packedGroup 6 0x3c5df854b032e0c440e394f1001e4cb41b29129067e2e1a0c4c731283a063405a851f0312082c06a418981420abc05a40a18596171405a8731283a003c3158cff0cb60284a018600814302d4398941d0c5633fc32d82cb0b8a003c0c480a10c01062605a851f0e6208dca0e40a1816a147c398941d0c5633fc32d85c5001e2efc05095c30a9a460c43c858b283e1d0c16382f5150502d60078765081602d4398941d047e0d3467f865b043a14941998d770166570c0c48f150f22375c6e5959906da0b720c4c7650666150c20587310a4a35e40f28bbf023e0f247518e21031223d21a6c7310ce61fd4a2d941f067f0cfc104421d8eca1cc4a0e80b507422efc2a3840b001e33fc32d821d05ea53c210ec731283a02d41d0834d074e1d940c6840b001e1c8c39b88c110e61cc45df8547283a082c10e884f17e208221d0d3d9031a08fc1ae855f041600a4188810f1b110d3667f87650e62570c23285450816003c5df83a1069a4cb41b28b8704be2de21e4c1e52a1a3a8a05ac7650596003c205924b117221e42e28731283a103c29283330166570c1e4957308f61d7405a83970bc9103e165840b0e62507420784112ae625143c383f5283e2944039820888230b2c007840b0b8a1cc4ae186610c01103e165840d801e492c45c8879236e33fa205cfd50ec902d605a905284470db411144098cf20db41b5956f0f0e019c71d44058a320f3c4a043fd971234021fdd40107dd022e398800b0a35003604583ab00190fe623d814e87e71c7c17886b307df4f743218c4e87bf0d644c6817c824b145409243dd821a053a177c731027a033491e88b910f21c7c17886610c86185a132cef1064a0bbc4d5405580aa080c10a945f05660f3c00795c5131a43dc81e856304c90a060a4828087af4b8422088f7149d0f56a3d90f687432b84a7841ff8eaa1d443a581fe817302dc05c86be8547177c32d89ec853b157414e83a1080a0a8c21a43c180361cc41e0855b19fe0b2c7e983d3a9b2507a1e0c01b001e1cc41e043d18a9231221e4ccff0596500c32d85c50c010b1e44188d9058d07fe02c81fe878f227405e43c592fa17142a5834d1505065e11c834d032d0f0619995c301661d9211bc20b03fa03520c6c023046e513a06ac18d01a909de1b680bc83bf44ac12487090932125c08a8d7f2ab5028628f801b074e1cf405089e3001906ae2ce825480bb006c947805d080204840ef8276824302341ae8561231204840d543bf8ac2022449e427791e20b7413b9232877319ac20385710aea3c9c04180bd09d61c241d9c59d02e2541a1cac6f30c8d0dbe00588368197032c1b4c36f0e120da2065c66b0ac20d5c0658cdb06dd032e0b980ca87234ffc202833a871f155498d8690871b1f94166438b8d0245ac2778385870a236214cc49505310e262ca923c8533161ca4541d18cd62e2a0a5c14b0531048607a8120839307440e487f286df101c9bc43698ac2101c12a954d02e62a7c3d84367804e4eaa1a4cf0d2495093e127917e867f1c7c9ee42ab89f2458a153c4ad0891099627c87c4837b158c5114085910a23bc3e24073a2c6147c039404388fe1e3c2ac866b080e09947a384330086021415582a70dca11141fe817503790cc67a3923b08fa3dda132c6790aa6101c26887070e0a14dc870825503961a6c0de806704c901fe04583ab247501b6203806d0e1201fa039c4070cd6125484983a710ca541c0e58072864f249c49287c285a30b446fd4321a306240c43b431d892654d42ec810a86332afc19289ac862f1c8c42142f596f20d3452042f1a66e2ada177c501135105a61b681690f0615f41e942eb8cce47b2173c781129502763a186610e1e22b443d809d162a2ae49798c4c85c3174c11f955a813b1d0c330870f115a215402b809c8217042c90742df8ba61c2a16bc5d30ec10b5697a8b7685a72364452844d1769064643d918282bb058c0ae8190859b0e640a842c7a65e133495242bf8a16202215cc5c510f2444215bc51312ed027e2a8809e84571cbc115429f8e960b9a107c78f041d0a762ec8a648527125c21d4291894a1f02038c3b300e10a263308d10850b1c447c5427189fe37da052c0a520e509a63888806843b195410e407f80fe1edc3b7425f8e521ed2129c549056d091e1b29370847719b413e90f912be1aa40044213890a36c2107c4850a9e55da104d3a1170107fe1c5873683ef156c24a84db0ae607bc29b836b08b623c20f7c4db269e0dac86441938ae6260a071c55b0e1a0d041b0819301c5073e2b8840b10c90546387815111721cdc37791ee82a3214c0a841c38e12084ca9b41b581ba06d20d1c1cf2591062e5d28ba1172e4c245cc416182c22bec3328b9282f7197432f8b2882c3197432f8af081bb058406e41538e8e2ad20a8c4af113104be16082f2822f1e3c71f40db864a26c44d7861f13650336398800b00362b24398800b064a26da028c5031021011e34a85d30ebe386c702913d1b6100fe55c831b1799002e005803f008e1c7406693cb00a10336023803f001605ec086811300720904a27405182f60b6c21c82412415011e01f836500161c74023817b021a014410184391aba2cbc9ff405182f6002c089810d025e00fc00d903f014a126ca27404781b600fc005801b019a0dac028817b021a513c1b6956f008e) (ReplayFast.packedGroup 6 0x223c39894010062234c331800f16de0b24104809d0b8e09bc1cb863b05860fd44458cfe859321e4398803111a6198ca0e800f080e0ab41659143252d0ab62e9818d05910a9e33182a7055906ae0598731283a06ac0efc4f903be0ebc0c680d4835702cc0d5851f1bdd06ae39881ab2b8622f405941ab8e62507c00781ab05ab52a497e41ab801e00c446993811172125417a888f0026198c5b781ab041202742e3826f083218ea0d5c00f0062234c9c088b9092a0bd405988790e36129433182d5072e4a5c0d542f590f211246dc928685b3452c1078209277233fa11bc73110121054a0f4085810a108a0d5c2df059502ce018800f0e621d940d580b308422efc2a388d30cc608dc19986b3032e0fa44be423780621d942ef871b092608dc27c80a5075e011489b42378062234c3318731177e151c05ac42105b102ce0d587650e6200c4007823706661acc05985432b860bd4adf905501690bd601888d30cc60b6600794f0853b198c1a594f0846f0a7401881ab046e56fc3fd8f07110204540878928853b06ac3b2873105371514143d0932b8508de2af800f16ca44bc1cb839d075e043c4b88929041106ae3b28031001e1cc420581ab08422efc2a382868357102c3b28031001e06ac1b295bf046e0ccc2a1828791a6198ca7842378062177c36841ab8eca00c40078731283e1d0c38f88d30cc606ac19980b3046a570c05a95be8357003c2059381117222dc77c8731283e08dc3a180310e2212540d582471416570211bc7650e621514ae181ab8eca00c40078495018e0ed4080810f03560c8c224897283571cc4a0f941d16f21fe433e823703562be211bc23f125d08c61cb8f46834b1cc4005801b0062003c39b88b910f208dc0d2800f0e6e22e443c80310462152c50693b3250e450c5244231801e1cdc45c8879003600c42ef8b1525e64ecc9438c4d189e0e5c2e98230846f2ae440289ff15921d0c5764231a47622c403241a5a7ba17a4a78839706860a1c1988308828719ac2038f4708de143c38495072246072ca3140ff989e150c63440b586d2108a04ec737117221e4943408b80363c5c5058237016a050c279808b26ae1d0c54185c528122a9404e8c3c816b006c78b8a0b0e2202d4279808b0e863ccc07f81a509fa0e6461b41a5947e2c5461a932b1bf5050e38e93dd29e20d0c1188286816b177c14d94f081434a345c040318062028405a829d034a0d64101945f008a006c38e83fd2b8a26341ef83110d56050c3038a110b5652120d2c0a1019a0a7405a803106b2080ca2f80450e3a11e41ee82d903f2069216cd5c501ee2634022871d001e0c44002870b0c0e170c1f683f1072e13e49c985e4834b028400d82e7019a1c7c05a800f28064f740d280db0f3e313c56c922912d50696050829d016a0d64a2f804503490a76050801b05e200c4101945f008a0a74159851906f60cf42bb82f511fe0b6217ac0a10406517c02282b3019a1c7c05a803100361c74007840507be043431883ef01b6248ca6c8ac4853b028400d82f10142033438f80b50406517c00d871d001e1cc414e83fb008a0bbe2e981b8853b198438f94030c8618042e289cb064a2b5211bc7310016004a05ac03101420156101945f008a00f2018c0a1003600c433c82f10cda1d9c06683590406517c022871d046e2aac42780b509f2130a018c0a10406517c398803100aa53bc086823706de01141fc42378142033400d800f07e5015601880a1019a1c7c00d800f046e0a74177805507bd0bbe0f28731027a14949ee89691d450a76398800b06b2080ca2f801b0e3a2aac48f8c1b0f2211ec244423780620284066801b001e0bc41f980a1003600c406683590406517c022871d1556213c05a812504c902d6330871f001e48f49ee88b910f2466446440318142080ca2f80450e6200c4a77810d1a0202d4789836f029f053c36a92ba816b0284007871d28be01142ce93230406006c01c82ee80630284a2f804500361c7401880b5023a03dc16f83de816b080c1ac829d155500c6050801b05ce033438f87430406517c02281010e62002c38e800f05e219842a680b51b7a44a40188a2707bd00c6398813d07ae00c205ac0a106b2080ca2f80451556213c2ec953481431cc4a0e80a1016a08dc163c5191bf908de16580b501421cc4a0e800f0c56146467f865b046e0ccc16386790ab211e42cd941f0712142c17a8bbf011a0174ac1820885eb1d0c32d83c4858f0b2c11b8333016a1cc4a0e862b19fe196c05085190e42003cae183c10c862efc2858def283e1d0c1e24237816a1cc4a0e862b19fe028487d83d2816b0284398941d016a08fc9ec8311043b04e406040b58eca003c39882cb016a0ccc05985072b8610340508731283a003c172840908f6507c37181d58cfa221205ac2cb0eca0284398941d0a2a08dc39880a12126570c330851509261c84a0e824d051a003c5df81fd0416460c1bd887710fe21f443c85631df2211443988bf114a1cdc28680b519fe19cc17281891ed6507a0c4c36b0f0e11dc37440b58a8a119487986d3045a168c342868703aa23a47be40a18e625074050818d047e02d4007862b19fe06241999403043a0d742ad82c72b8611e4006808d029e0c440e380f303590b1e32d8549071908760c49403066602d4398941d0c5633fc32d80a1047e))) (q (ReplayFast.packedGroup 6 0x3212039c06900ce03442ef8e450e36006c24a8073036a037404f808502ea17e2039c01b0f5a1b42033c013003601a463f80d100a6507c43380670caa198464280732b85019e00d941f002631b463085650e22235a029c013003631b42a295c32126004c00d8c6d092a151c5df85452b86150438d80c7021e04541b590970532014c0c68067034202f40cd9255279d045600d801318da1514ae180c7092a151c5df85410ea2507c4a2834f00e60fd40cc8c85037a14e2068c71b0026006c0348c7f18da1c44644865b0466045406882472126570c23282550495091e63685450a8e570c5df87a706ca1e42068c115002601a464482470a2a304463f874701a201f2123c01300360a6c63641158026006c0348c890cb631b43888115048e09ac125c365283d091e6368547177e12541234115802601a41198c890cb604546088c7f0e8e092a147cc6d283e09ae63081a518fd0456009801b18da177c2a285472b862efc1d380c7022a043c0c6802908064ffc3684233851e32220f3c5c70cb62e142f98c1080d308fc119832b046608fc135836506220d8409c876103620f3c03b85d30d7601a40f3426b846608fc3b081b1079e24b438485d3059e226c87b8da51abe0dd403486b104d601242dc42c58ec206c454885d3113508ce00d80130e220b5401b8c850caa08cc3a28365283e0b6411f82330622071c1b18365006108ce16a82c512260734009801b016200dc1198c850caa1c4416642c580260b1416a80370466006c64286550e22231c77c88031226073416442d5847e006c00987111912196c16a83650622507c1b181c70e8600c416cc0b1118e3be416c82df17522eb216fcc531262318216cc9e70eea277216ac01300362e1400982d50162322432d89b518a63184608874712610b56009801b1912196c0c687110e360b14161884f05be244c11981cd059b231c77c880305932e1411f801b18c230446368c850eea0be419a826f283e2c8c6eb8dcb05ba09aa162c71b27b206342a082c3109e00a416f82bf1226131c0e383a7013d0b0e11f8017289d02c60588c52857f03cc48942ab8e520e2a142c2f9050909a62488268854f0a9c57e834716e50a9e1a5834516210a7e3a19476853b0b143fc42558e861a0c90141a58e5a1a0c0d242378922204c15a422389221cb438141db8b8a1c442f0920110fe1be49be41cb8e861a0c41741aba76a2dda0d2c56516090506660839919ed022e0a084d3167100c62a88030810b154424a878d08250146891825500ca541c71381cb1ac500c624a8a54802700c400780130036033411182e7010a0c9454988050cc6014455c854b057d01460098051011600c4009801b010a0c945498663044620141738051019a1c7c3a187310016003c55d85050dea1534178849500e62b0c1898a78810b004c00d822305ce014406687430e3a00c400789730b32198c042808b134e152c54185c328b9022e90781110355021601889730cc6033438f800f0e62021404594010349021600d871d0bbe155c0ed84f9045e2aa404241db92c61c7c007923d276622e44d8887903b6125416f42238026006c38e80310bbe463c71c822f008a10e481f81f528ba513a0edc97312c64bcc4d74051802603343a1801b0062003c02881db05ce088c45c923d046e1acc4b989ab0b32124c3318547005908de192850d1579088e3888223064a2a4c3f78abc84471c444b987ef1355076e028801300361c7401885df032f463c71c811b887202d60fa945c80a3004c0668743003600c4007871104ca48f445c88c110e602d417380510cc655fc9f38abc80a32c5c58c805112e502d6009801b0062177c059d18f045e0114042d03f289d004e3988031001e177c05980850842004c05a811b0666234c33181db032e156427c859b05b2507a0edc66306661cc45df84210bbe570c820901100f20e646b38f32832f1cc440482cd283e076cae1411b9076483c08d8023044902d63988bbf0a9a152c04ed5c321260cca009c731010a2efc01884210166003c4698663002602741999401032e25f45bc8105053e09c204ec09d09f2088a04ec03111a6198c05a40138e6202145df80b3283a00c400785df0a9a152cae183330e3612540ef82ab0026125404e88d28447155c398941d0062177c554818d0449077e44e836d06ca1b7c26d95050bf2430c34e868f06210276189809c803b00741884085816600c400787310e22156c469866303be0ccc111808509f2142c2cd897d283e0d2c3a188ad15063ccc7a986ff09560c12042c22303be0ccc042803111a6198c059800f0e6208dcadf83650846507c38f923d0c8622e4ae191450cd611e41cb95b91272100466b422383be0ccc04280b3001e1cc42a495c3229642f42b7849b04120fd4111941f053a13e4254851722b233fa111d2532296205c56682230b750a7652889610595077e04280b3241e043c0d5c83b0e360adc85e92611251021601888d30cc602cc0078731010a06ac1999401053a25f45bc9493062e22e4ae18a1d228a2dbc1cb912d084506ae04280b30e6250740ef803111a6003c398829d12fa2de4a4988b9143a2dbc1b282d5283d02160598731001e06ac19994010a92570c042836d0326088c67f85bb06920b2a042c3330e621524ae194010062234c007941f00264e0445c82a7010a) (q (ReplayFast.packedGroup 6 0x1e944a980b908b615c407780a3032a048a021c01300a60054629800d006e010c0258667082e234434c82e919ad012e00d8c11283e1d0c6308c7f0e5a171424887110c562c8c33188c70fda2e12021c6670f1e006c2a4854b2b862efc23f8407242a020c20b87a511b500de0068053006e0db41be836b0d3a1f3a01bc00d00a600dc11f854f00861a7c350804b19ae0c4424582e9289e071c4b3875929d250ea025cefb2879010e2a78ba70b0a1832006c01500a6010c02e800d031a0d941b687890026006c642823318a631842488def09b607bc27a84f906d607842d9804b084a1a8c0a595c307560224217400d8026006c63f8c89190a19fc3a28c610e5a08cc32d8c530e22507c03391f9003615242a595c3177e05cc1ab842306823d3c006836106c609e41e340678026006c6428c53136a2e1408381e680bb004c630804318fe1714119801518a61244029805d0f120db40b480ad10d21e240b480af015a004c00d8c530ae618fc5108bbf12f61b242a5808480bb004c00d8043046631fc644865b002a314c0298711283e1d0c039801b0a92152cae18bbf0cd611e41df83b9031a0e3a021c01500a6010c6f98013003632143a2823f1912196c6308c530e22507c394868100ba0d841b18311104247e40e3826d0a96410c5df405d8026006c6088c61283e1ca46428745031a314c388854f1f6e20841378b2323f215242a595c3177e48cc1ae8f9310ea0722021c0130036322402e80430f96507a02ec18d047e006c2ef8311289e071c00b91290449010e0098c610e52196c00a8c5300a61c442e9823f0c1a19f43a191f9003615242a595c3177e101c23c805d05590056029801b0026177c38d80150a26483c2678067190a010c3c7806900d630448fb90010bba07ec1c0835701c501ae00d90fb283e004c63f86890b8e124c2ab862b1646035407340699076483c11f82bf00ed019e02980d10087014c00a84cf072e006c87d941f00263224021809f18fd010e162801580860d94021801300a6155c38d806718fe01a41228b2301a2321400d941f0cc6006c00a856314460fd4883806a80d3014c02180670026322463f80c700a5019e11f83112ab60d8c04940438026014c02180670e82318463f806900363214036941f0d12304407380dc81a3199c05fc78f090a02fc27294f680d330443a385570e3612540e780690cce096c468801b05ca2e8c12c835e80d3125463f8c89062601f2033c053047e019c02180130036318402982e1190a01a4036c655283e1ca43888c890d0227243f18b048087014c2ef8043031a0344036810f06da1c6c24a819303be2472087c1f709e901b600d8495106601b4ae140d1847e019e24a8df92a09010e009801b00a6507c0338c7f0086034400d8c850d1217146088557092a035406ec62b164503563a8826f0c6e22445c282f903d50346009801b190a507c009801b0466322463f8053092a03446f195c281a31c4414488d926d1010e00980c719121c6c2ab825b0cce006c24a81cf01a211fc203804303360d7a068c4950036570c2a68bbf04b22e8c46840c78036507c24a912b072e027e22980ce80db155c2a68bbf0a3e25fc06a406780ce01a62ab84950b4e0b04350863c80cf006c17080672b86006ca0f8013190a3224340818d18c21ca46088557092a3edc2d38821058209bc5919233055d019e0c6801b0a9a2efc28f82c301a9014e009806900a6019c1b2806c810b06dcae1406d803602c463f8711283e1d0c0368c850caa4782036c01b18a602c463f8085013e198c3308b2300da570a04fc01b283e1d0c62985c507260e5c1cc95c308f63d1a042cc7f283e1d0c042408f8e22196c0d240678026006c04f8c85011e019c608874700a6314c0588069018e1e1c1b6956f17461fdc04395c2818f195438888b3191208cc3e9409f811e019c009801b1822014c05880691c8a1d1c6298c7f0e2208cc02b844f2b85023e0098c110e8e014c058806918fe04f40478c850caa004c00d8c5318c21cb42e28711046e2e12047c01300d2014c033813d18c2304462980b10922006c63f87470b8a2404ae1815f191208cc32d8a8280cf004c00d8c110e8e014c6298c6d00ce321432a89b5087e2e12033c01300d2014c033801b1822314c058808f013e11ec863849b0aa6169a04fc013003601a402980b118a6304463f87470b8a570c33083990725023e63f941f0e8e02163888c890466196c039c07d04aa015c1cb84631e8e570a033c01b18fe507c3938c110e8e314c05885c518da1c442ef8c61027a14942b284911202570c0338c8908f601cc1cb83eb07765454a57885f046219c4adc8291113101ce3a3822305f22e12033c7110cb60a3a029c05306ca006c03382870bbe004c00d80690e36014c033849323ee01cc63f941f0e4e1d0c06887110cc2231c77c8085190a2eec4724085a3ee1c442ed85d90a2a124c2a8914d12fe4e0c047407398da15142a395c3177e1e9c0b99379080e476c295405381a21c6c2ef80730926014c1b6836b2ade2e8c28a84770312115c33980a480a701cc009801b00d231fc06880530e2230cca0f90932b8619844638ef9111a021464288e50fc64ad2042c0730a2a124c38d855122ba45344bf839d28ba24a42ed83f680e70344009806900ce31fc0298073128a057cad083f50f76) (ReplayFast.packedGroup 6 0x24049808128be04045e08f45260a038c55e40d1a60a3d148b7945f0e2e0342071c00901bb2ae45649177157503569828f4522de0d64a2f87170172031c068c2db06761c2c6e483870796090c0028b0d2375031e0f2898d062200141e140b98406085438b82ee815f188c63540939782020400485df22de01dc535809316ee02bc7a2808e815f1c4439f930509f22de424887290aca25f405180ad815a05640a6922b230102b624885a11ec621c40a4921a81471d0c48381590569027e31186830322229c12786ce8127024c18f89a71e8a0c7c004916f14c201dc2ef8a6b011e1d0c39f930509f226a424887290aca042440c80671362027c13e852c813f1594394871125c6235a049c00900ee2ae439d8785011e4c1455d8963020e45da047cac928262e1a044c9af063e2dfa040cbc10102002439f85df0a3a02cc041d5971561020600485df043d01f66858aee80ef2af45bd831f1355019e4a5831f143101763a18152802b0c34006d44b0039002600d8013001a00248b7892b0c56004c00d800d001245bc9c8892b002a30441b28c8d00ba3214105807d18fe019c03b407da2de01f203bc68911ca2364447904b04da33f2033c563088d0176172867306aa44a413e808106c6020c40e4009801a006c009800927223224495801518220174642806706ca32343408077047e0c440e68361058e31840e38729208609b4410407798fe08cc03b40678026006c004800d272224ac00a8c1100ba3214033807d847e006c188892b27b2087400d801518220d94646823f0622049c636892b272231841d0886318a5019e009801b002a304463f823300ee092a02ec36522520d84041823b05c611b200ac34517090026291800d001200541b2801b00ce2e0c00d800d00ce31ac64586e700120d0c1818c8300fa017463e407d8d122f049828c51230e317a03bc6890ea60c82033c00d00120d0c00d807700fa08fc39d83110eba073403380892641019e00680670012005403b832f051a006c1268013061625f41948b7b102a0d440eb8bc1260a2ddc8be8b7880fb006c5c3801b01422e045bf861500fa471203bc00d010a01da044d30507b63622042c73b0eba4c14034407780ee31bca6c8c6680ef0bfc181874d17824c1403b8c8118aa09a46314077a9b231348bb8c5a802b3d1400d8627265a0d0c9d680151702021403b805d8e761d745e0930500b9021630a936900fb1f4c46e401580360d141818c0717824c140d5917718090026033800d003619b403e912904fa0d941b080150012020c373827d0cda006c00480832642536455740838bb205bc060407d9e8a006c006862700fa005400d800d275a189ca6c807680fb006c00693ad29b228dc00ac2d7002901de00d8b7e80cf003400d8c19003656fc3fd871706ca354ca6c8a1f047e1cfc00a83110ba650c202bc555246602349ff81f3035a082c47c40538d96448a025c3f5037900de01b83b300a100de1d981d0801b0034982800d1e8a0034291800d22de00dc00d87110096015c39d875b0eba1d7c0338069054601ac3a188cd10b201dc029807398ae31244988b7a80a70a8c388874311322364459807300a501de0368b8080e71a043fc8c5b0c2a1f4a036cc4f020e0cb2035cc55170e321c6318745126101a611f8913038e0f9438b81d880cf1d440dd805d00ce31bc6358c670c2a1c9c6248c690a920e2c61c40678a86151462a8c51189a24cc30a8c47189e30d42b29309070a1dc202ec913038e006c6c482bf241a4d5202bcbc10019014e3888c8b18be31f439485650546320c3448b048063071c0d18030809700348b780370036177c4f5873f0a4213e44d9804b0e22269c4d889b7135225f43a285c70e5208da027c9df13ea261c4e9872d046d012e4d587930a8615144e989c5139a253c4dc85650d021ca42e38779247e23641fa8879111e46c41cb93ff084625d46cc899c80871a045824037801a3d140069305001a148c021800d22de006c00a873f09f2012c02785c500a6196c30a805d0e861c9c01b805716f6315c61c849104e2290c1b48143180e0e5c14240578c2a1d0c01b865b0a86023c02b8143186d017627c80530c2a196c637854300ae318c3dc81431889015e388839707ce48040ed815b1ab1014e645872718d6150c62f8b830922159493a885110a6217443794ac809f1c446408c670e86150c63e865b115a215462d92fb16fd012e4d789b3009626ac30a8743006e196c388854304aa069403e8463046226ea025c6150cb617142528711130e27a44ef85430e5a1ee411b89c30e8e268c0a18369072e040c0ed4043801a148c006916f002a1cfc2908c4d189231540218c51011e311a021cc550ea215146288c47186a185498481430572236200ac717047e174c6e4400d80a600340d3800d002600546298053041e006ca0f80131912010c6428681009608cc85e83f5009d012e28c876103620f3c384889b09d9010e009801b0e860b5c63f8233006e452cae140378e22152402b400d80a600343c7803706da0dacad78ba3017a122c175836d0f1e064c3fb891c806f004c00d8037001a005402980430c56239c5918c5318c231fca0f8c85090a1a24396804b0a9e195438881ed13922c1413783f50ac63044985812322c214ea025c54f090a1e3c2a4854b2b862efc3388ba7077e)))) (q (q (ReplayFast.packedGroup 6 0x1c4c38a8b9a800f034438e800d0026001c8c7810d022617c2003c013001a001c068800928be0d6410a8203056601544c68b4a8013004c006800701a200242ef829715620d4c24d856f2686430c28884f68027003406880090bbe004c016d18f021a044c05480b2802700b4006800701020024009803900822b1c64280130102314c0688359131a517c4e38215003a001408085df0c0e00cc4248c430f562002019c65506b2002c38e855903f219e46448623006627f415589dc8083034401c8215001a517c00e8241007a001a01cc0810026034401680070e3a00242ef876d00722ac43b48c8518a608bca2780f9207e01040a28087188500664b78019141100e606880090bbe00e4184801d023240fa01cc0070012034438e85df060e08bca2780f9049100d648f8dcc805b0034068871d0ba63724120802d231e04340898038805b0034068871d0ba637241208007005a00d4a2f83591c4900d62ef8013001202040688007001a1c742e98dc9048200b4385848f00161c44591876d1562198c3b4875f06a6084c6198f0f19120384324867d0c1208bc0028d5d0f56019452e8899114a1b3c071813f0c4605ac4b7402d8e3a174c385884f093204645b68248801b001c068871d0bbe011401694ef06b6463c0898101001a00d41018282806b0344040800b0e3a002400985df006a2b1c0738c8518a6177c05281f9091e094c621400d81a200b48c78113021a001c2ad835b00120114040800b0e3a004c2ef825b0c62167424e82b3158e0cec0f882ed001a0c446d1875b28620182016c00901a2001c022871d0bbe00b402383df15621d7c3b58e3902ee05f4384871d027650c419b403595be00d2023c007005a0adc022402d81a2001c0228009008e083c0164047863a0f7a016c013001202040688007008a322432d85df0016011c06a876d01c20bb46b98e39045e042cae28769001a1c240fa859d005a2db4020923b14b9011e56f86670a32234405f87cd07be1dac55840458bbe002405780d0806b038417681028067059405383c280332b6c1388ad6801b0bb40068221127e03a2006c01903e2017c6d186bd1f29001e068804504060854a2f800d05661c740198063000e011c040801301a2002c006804506b2085438e82030066289c2f7945f0566132c004830b03ca04744c68dbd06223e140028ac704c20974666809525aa181c1088d9d1b26369c6d6814d006902561e783d4800f03440068045042a1c74101803328be0acc0038063821a357a003c04701a20034003804506b2085438e82030066289ca2f82b30102004c4c68dbd00c60c447c28c8526ae025496a8363042228b2019c0d1008a080c10a945f001a0acc08080070102002c38e80090026177c02383df021a18c404f80e7006625bc56e8ad70a122004568847b07b9027e2658c85253621dc4468655136a314c6368c8d18fe14243938689256a200445a85fe808f03440228203024a003600680d1008a0d64101821528be020438e80090026007400280c50a4a04f4563804704c209746d482a91b0e027c21c82db1325027e0f2898d1b7a367c0768d9b03022572023c08100260344022945f06b2080c00680c50a4a0854023810d0071011e0f2898d02a9003600480d1001a0116068871d0012177c71c8045008e046c8c74047800e027c009800901022c8c33180d100161c442ef876d01de02d40318ab106a617ec0238c33044e1d5c3ff80c703ca25bc9408a0915ae2acc574810504de3842077cac701cf186463f40c784ba304414a8c84813f034438e80090bbe01140cb80450102034400580090026177c3b6809f00c62ac41a98c331646198c24d802c816b002404fc5df0bf9011606880090bbe02cc083400781a20204005871d0012004c2ef8791013e001c8c78045191202d419d80c727962b7a063c71d231e0434022833b093a18c4a77800b27961ad42d78f1520023b5c96894d9028102d62ef80b50441001e04080090026001c04f808101a2004c07383590406049406340e78012004c04082ed01c203ba062c9991bd1027e04f80810012039a04fc0d10102002400985df013e53bc8c7810d0a4a04f402280c5040600e405740c581c20bb4762409f813e0344083835928be020438e8013123e0314063c0c71369027e068808100160024009809e82071ad4081409f991a3224563809f18fd041e00485df045e020400981e5289e001481f8045061e0f82081c5af1d9103be0f284bd1d11039e009800681c708f450440d5810200240098ac681a30204004941c815b150c24887290aca02b2040c523010102be133800da8be080c006409396ee0c7c4d34081a2de034405780810406517c02280930a821c5c00481b3037206ec19d82db165e4004006853727fe2a842b1880f10b61a9465440d1815e0204101945f012615040f140af815e002403b40af815e1cfa05cc31f134902be04985430012148455c8b77063e030a033c06713fd027e32d809e812702040048bc10126517c101916f01c64c1400680b9135602bc06a40b9812602045e0800928be080c982800d22de3d14071810101ce02e43118c5f22ee322a05cc21528be1c5c05c80d10f7a170c8b793050202177c06a89eb0bc621fc42c91811351039e049808128be2f040048203260a00348b780e318a2188c06a89a681c7) (q (ReplayFast.packedGroup 6 0x260400940518026001c2918c7680632e7c018404f8e32017a020c07920220002018c4790f9219d41d488c51e45004e0188013283900c60288765006201043c3836b00da0192020c03100a2003c009804100ca016426f85bf06ca1fec565870f19fe0b2c02782090e42226433f8235114a08b404e4059808201f4032404180ca137c009805100ca003c48d80410a8e150c2a2806900b207fc1d486750a82003c3028c4d0bea01cc627404180a200c4032891b001e1c3c020808100d6016439b88b90bea0d943fd8acb113101ae040891b075a102c42387df0b0101060328051001e00c448d804100b217d402783650ff62b2c37a4041801e0eb403d884706ca2b2a018c051001e004c03280410cde01ac3eb8031038204e41888229283e0b2c10485970d125372035c013283e0144035800f16f214042b287c480d7004ca0f805106460194020866f001e07042e8806b0186003c0358059270222e445b885d0e3e1d0c191870f0596269c4d488f7092215945c7830109ae17dc457406b86460eb416589a9108e2e3c344820880830104032801300fa01aca0f407d80a215042a195a5066501ae028871f0e860104032800f09be16fc02787fb046a0edc628806b18990106009941f00a2019402084df001e01f2040c1610752211c027407d99fe0b2c3418b8f16f10106009941f00a2019426f807d06464e8c02089a880fb1d0c028800f00f70c8c9d188d313520d2c32f88f480d71c3c03540738e6e22fc3ce837280c34f642e580608083140400785650f421514877868313e201044df406b90122264169406580a2015600393ee80a301440098c6c80a30154032806b06d61e1cab7836d017a1e5c028406b80ca015400980510fae00c403583b726d501ae495941f164631fc642806b23c501960098b8500aa01941b5878700a201b633787970fb209da032c05500260144495866f0e2a3184a0f8b230e861ca42b28065084e211c63f8c850cb21a245118b05105e0fd405889452b850196630871507520eb4ae1813d18a602c43328ae480ab01540098b8480ab01540098715008e16fc3eb806506ca004c1538b5119122c8c63f8c85182219fc2e4826f0dd601ae2a095a5016101960098055008e16fc38c87151256507c6448b2318fe32140328c11048e478a032c5c90e4e1a0c1a5865f0e2a0be415d826f0672224c375816711ba1504a30877880ab004c5c280510e32017c009805500a224ac38a8c89164631fc03280630a8e15140588069977e570c029c3ad00a501960c68719108e17341d881b880c7197c64283650cfe17244ca8c1080ab004c02a8b8480c3244ca1c862880ab1c54028801312561c646308c891646507c32f805518fe017e11f85cb1b9101560e581a52b86151c05883a9177e014e0e18b9c806319bc10087190b9a00c2028c013008f001c63b40458526255caa740178aca005a020c3a30b9a01442518628802f167c8bc932e80273d1438b8007002e208c982873b0eb6004c2e580452471004e003801710464c1439d80470ff61d7c3ae873f09f201bc8b78a6100a6197c03b80130e2e0104131404b81262ae200bd30522de004c00b873b0ebe1d743ad81c100c2108c7b4931a808301042a18c4d18aa313c0b8931b10ae128c02590e0809f4d045ae4041884630c402a81d31dfe1c2c2e18041170e1c54035804e8083108c618805500be010405080630e261bb4a9d8b97029a4fc2031cb81160a1bac3938af680bf30c438a805f136631440518c5e80bf1c544598893119a216402f861b00da028c34086eb073e2c5a02fc9af034a26a202ac05f00aa2e1a030c7170b9a25b4385941901fa035a02fc74300be010490f85a10e2621b46268ef90315017e3a180558e2a487c020c5632635005e0429305000e45bc63a8c7918ca2c844f08bc10012298c62c81a518e1004e38b8013002e172c39f873b0eb648e402090e301f201ec6e440418e761d6c91c85cb0e2e08fc93b943b070618a200bd305002e31ac6378743002610845e081bb008201cc4d540418cbe194c0bd896d1699005e00b8a6100a6197c982804080a701f45494041802e019c2a38a61011e004c210806f0082543439c81d7034a26ba020c013002e2984037811f00ce151c047874305da10840f2873f09f2011c35a80412346241c3bb8e1704722de2023c7170b9a211c022d0e301f2372200bd305002e004c39d83630eba1d6c0e084a302f2295200bd305002d010635a8713126635c2018c49f0bd9005e009873b0eb6080421081e50e2e0114018811f0382005c020804700a617340948dc880a74d044b440479c2e06e42e686b504ae2a2c70c86c30d12320a020c9490cbe055a018c73b0eba00c402040458e7e13e439d875b04021d7438b8bc10382005c0dd8045026230c2022c0452a165434a8787390e52235a022c11f03ca011438986ed0e2a54ec6b58c4d18aa2e5c5d081491315011690f8563094614e40e3817528fa0c42018c70900621b32020c73f0e761d6c00685ec8027001c6328013260a001c411873b0eba01a2009cb2108424c14003881b03ca2f0408f88ed1ada001c4768a99023e002439f84f91c2e004c8d1921f0ac6337c02986c500731ad470c40338a8e2912009c009126e226490f91a310de337c2d283bd137a32744988b8c801b1c5c25b870a8013) (ReplayFast.packedGroup 6 0x600680050002001c2e58b5e801b0004003800500360772003c0050002006c00393050025002e7a2800a800b0014000800f001a00742e5871d0482086c0dc400580020c243af873b00160004184876b0ebe1da4007929d001a172c38e8dc90486001491c8fb128f60f8a002c0010e3a0c24006800f0b963724002875f0e7654d410d8207109e1da48c7821705fa149409e81e5173e48e4808893501f603f402d802f02fe04ca007c001001e003400d802c801f001c000801b00263d1400380010036004c006800f003a090c00a801706b2148cae2873b01ee03d43ae85a706c6295200bc01b0106004a00ac00d00020074120871d0069003e00380010036005c009400d8002006c006918f021a098a006c0010036003410b8015001600c4080821b008e007c387800f0fce006403a81110c660bc417380cd25121d0c1cb802104ca2cdc168827480433c5c57380548033000400a801f001a085c0238031060e086c010801b1e2e002c007870f020236f417882e7019a1d0c00c834104da032459b805511ee2d249c38b4480430054000800b003e1f9c007800d042e011c01883070436081c00d803d05e20b9c06682650f221534aa286510cd2036c025401f8002003410d8031002a006c00f866f00ea044407b80f301ea18cc94483070016006c38e81170a4a010404b8faf026d007e000800d042e011c80880150016006c17680e1003e19a435a85af24ae040c6ba8df100a2061c0c7802a803f00040068217002a011c8088031060e086c103805d14ba006c10b80e105da002c010876d1b7a2c8c00f8c5318860d04389826d1e161d0c5478d6480bb002c01e87912a89015678b837f10d6202462a404b900a0e9437a4047801a00c400083a90cea006c31985ec8083079404d40198e8650041788379008e006432e8665064a25e2018c041000200c4006401f964630cc0708c4318a61c4c6fd8a4c80330de402e801f008e0062018c3090ed6085c00d871d04fe173406f81c7006253a2023c00f05ce13842a682f080830004006801500160104292821b253a006c131827f004a17ac8358efb1f29010610d8207075a131200ac00d0002010400d806f002901060008017ab2e0c22006c00d0001004e18c8c76801b006c05740018002004c0314001802650749828001008219dc009941d00ee01ac00b85cb24721cfc1cb8f4509f2023c006804b07b2150c02a4017802601dca0e916f14c201ac02080470002017c7a2873f011e13e42b2930911be21cc97f806900e2012c9cf854308c6005a023c013008e45bca0e404780020104102804680b3154c2149464808f000402086770026507403b80670a8e011c91c83971e8a1cfc04784f901b2012c98283d900d6015696b867d0539011e009807700ce151c530941d0002010433b871900be4c14037806b00963d1424884fb011e159434193f1053a049c1cb80df0bd9011610282190051010600980071045004e000820d00aa0004106800718ee4c14000820d00aa004c10680008027004c8b7804680671c5c0224013800208340098523000e243a009c001041a001c48780330002001c39d8bc10e7e319463a878514c613e4009804103a6118c2328c3b009f04849474041800e1cc46328c590082097c63c40458f0a3c52019c001041a001c9f78c6518b2206c019804100263d14487404189f2140c39f89ee8027001c62c8c790e522cf4632400180821cc40098007000250749f788eb008a1f5c2df8182808b010446980130002001c9f78731283a23ac67f865f001e01b44c0804f00ca0cccae1854906ca228c0a884e1072e211c56540018082004c00393ef0002156c02c80450f1e19bc4688519090a18b420b404580821cc4a0e800727de01643eb82cb002633fc02285bf120901160208731283e01149c34059800201044698731283e1c7c3a1800727de1c64007801300da0164ae1866500c219bca3580bf114604b4199406180821cc4a0f8013000e4fbc036941d19fe013c9c382ca80b3010400393ef002601643c7847f00c22e7ca8a87c880b3010400393ef0cea004c03680010ab61cc4a0f871f283a003c67f804f0752211c1658073041100060098041000e4fbc469873100b2570c332941f0842003c5df854d101201e43a1870f0eae1f840ae9011283a25f44c0811f04720002036c731283a2604a01405980821cc4a0f800f0026011402c8cff03aa2e9a02cc0450082001c9f780130e622efc21088d3283e1c7c3a1941d001e197c37a854b13020cca022c041000e4fbc398941d002613e40228059280501060208063002501ae55d8b79063e26a2034cab701722dd2031c5232839017e0448ac080a32d8c5468dfb197d01060208013128e014202cc51912850106028805f0cde004c3c780590a46070446884850f2e105c02080630f66490a031cca72635018633783a926b90106018804080bf014438c806100be004c2918b8480bf004c028852318c201646298c7f0e5a2c8c644865f26d624ac02f878900ca570c2a480410ab60d94608874700c605a4334848703c211d45724041ab862c8c5df811f12f60102032c4790cea00c457588c3077e067c9a7405f802601442918c7f1646322432f805918a624aca0f874300be570c2a482df1369017e3e4867500620fd420381c1190a06f498d405980a2))) (q (q (ReplayFast.packedGroup 6 0x144be834b006708344b9402d801e069400dd3050045002e007873f0e76172c3ad85ed001619f41ec860a8017003c10689730cbe00044be834b0b961cec3ad85ed1e8a26dc38a8ddb075a001a002c0030003000400793050066003c0058371253a040400980050036148406e802c8067002c1b8929d27f6001400d803512c600cc8dc80ec806706fc01940358fe24a72014d31b0a7212840144033801600ca00bc017003900ce1a9946e8063000c4d9402f8e76003a011c9a9000a008c001402d800a2af200cc02122c5005600a8003134d005600d8005157100467a2800e800b09340008f75000a003c01d8f45049a00049fd8f94800b368c00c831b002209340008015000a2e1200acda3005609340008f4500290016005837127f60012015d16f001d0046126802c801b0044001c00f22de006418a800f170600bc7a28b87001a19f434086831702000c5bf400d803a006418a800f1e8a2e1c9828b790aca04ac015802f27e20034247924716ed00be00c8315001e00bc9828b78805f006418a800f005e3d145c3402f803a140c00c831517062dd423285910132097a014d555005100b60009008805713e4012c73f001d008e00d8aba80431484007401f88ca007600980011e8200740098b7a803b004c4d5801b0032004c6994019802600045e88017003e0094007916f001e1cfc00c801d0a061c44010800117b2196c0158521179900660078f450045005e010801d0002003c7a28017004600641d1805317662f345b48509004e2f3c2b2872925f600bc429814d23ad008e0008bdc8033008c00b800100321c4c38a8bcd29de2da2011c001179500660078021003a000400c814d02c600b4011800116d2003c2b28729005e01bc5e6402fa6924bea016c001003a00640b180170042085ca778aff179a19940138bcf005702b40514027a60a003a00cc019004b003c0008023a60a2f3a00cc00f0042007400085030aca1ca42d0886f10e2214c430806f179a0a049034017801e01bc00c800f1e8a008400e800117962f345148bdd0e2604140eb8743002e085c5b4820d2011005e514853f002e2bfa00cc0250746003c7a2802100022f345ee8713004e2da410b82a50a7e2bfc0118f110b86172c2e6873b17ae509c00c878b160e1bac1378bc4804f003c7a28001003a28a40eb8025179a041400981e505fa047c788800117ba172c2e6916f284e00e2012c06f001d00860078013000e151400092f91795007e0008bd2803b00044c440138a46003a008c0010039003e009800e800b0d4c0088004803b40244be4019a53a0d4c44480f51229001e0038019004a0c2c048916f0161001e0dd8007051a0064211802506160244310860501623d1401282fb000e0064380802101fd00660dd802d0cd6007c003828d003209440138025003a0c5406140279e261e141b7401f805a001c14681bb0032009401686210e02101c3358755003e19f4075864b0ac609b44508fe12a7d00960008030804309bc34087510eaa0cd415088250de223848b54007805a008400380b0804300842a180070002246400d803e8043001ca3386790376150400080b101222ec41c8804906de04d419d8027004a053a003c00728cd00660658422800f008438b81bb0a820d74015802d003200bc003817320620d041b392f1057a09e43ea4007804200bc2a081bb005a19e400c802b06ba0d9c978800700520af41df81af02da03940f44007805606ec016803303e648cc0038f92805f06ec017802c8063238c5e6402f811a509438b82031aba0cec20193fe805b489c1e88c38805700c4407802d006220c4017885b0b920004399801b1e8a32a40dd8857033a1d442de89370056185401a887d110e224c3ce80cf254a08ac31a879b01e21b3c1bb843d116a20f42c980d30ad20c9a01ac72b11ba45aa018c5411e8a00bc01681bb06ba1c5c00c8679011a00c415881fd018217740b89419035900c60dd808d0a82006c1ae846f006205b42b68dab035a50549d78040806311bc4a882dd246609cc0188059073600da018c01906ba1c5c9ff8057080614aca0c80c0805f3d14106802d000206ec01880351fb600f42eb85d50516013405d8041016e00ba020d31b018100f6306860f08be4c9201ac1bb06ba15040b98035088e51bc0d4403584da06ec2b18035106224dc4078733101a32a201ac17306ba51bc6d5403183761504016803126361c5c0fe820b1bc900c60fe87170062175401a803782e2030201ac70906ba53a46d5853d246607141ff82dc805f0f3c2c7402d800206ec1ae87170a8219b4106844b0f0a00b42e9802f006a576c326403584f600c610581b8805f00bc0dd402d803606ec016802f841607f41c7402d8cda06ec2b1802b080e0e54384807f006d00ae3a587510e9e24dc4078733079a32a442d872b05ee171430a8771265e236443c88af252e129c20e8c3480431c5c3c58021005606ec2a086b6805706ec0458671230900860dd835d28cd007e39587550ee6236440f953f172a22aa00ecb770a862dea00cc01923120d746d580f5011a16b402240198746011438c84a326361e8c94785eb0e15005e332893a80131c440044015a7f604ba009c01b00020612007c001112d003627d85650a8612443fc93f111b2237c4298873028e481a003c0b701560bca002c2c126a5) (ReplayFast.packedGroup 3 0xb600889b6803f009c00889b7004a13e412f80228037004c0128021000e009c00e8011005613e4000800b000600544db8023135a26941cc911d25090036000800c8033009c0114017800626ba005c0030015003e00080031e220014005c031003e2692002c00f22de003c39f80050a420052002c00f000200144be800b135a00c47a289b7002e0c0c00e930522ee008a00bc00f1e8a004c00e8001136e005c32d897d0e2a1cfc27c829f0035005e2a2800700322692005c00f000200c4002897d0e2a00347a28017002600744db872b001626bc01a8033005a15140038547134a014c4a540338cbe00ca01ac001001a)) (q (ReplayFast.packedGroup 2 0x74a9d8033034a26da005c009005617ac0074005805600045cf800b0009002600080030036000401280210012004c0038027003a00bc3ae875b0056004427c897d003e118c0168743004600544d989ad0e521594248865b0212252c1df803525c60d2c4b9804f14d205cc01440358e86010c5db82311361) (ReplayFast.packedGroup 1 0x13001a002400c820d000a009401080070022000400588470ff600ac00180170062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41781 : (runProg 6 (evenMask 217) (s41781,get4 s41781 0) p41781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h82 h89 h95 h96 h100 h109 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z894 82),Z4910,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1900,(R (R Z5510 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2635,(R Z7032 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z287,Z3784,Z287,Z287⟩,⟨Z1067,Z5045,Z1067,Z1067⟩,⟨Z2071,(R (R Z5646 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2827,Z7437,Z2827,Z2827⟩⟩,⟨⟨Z440,Z4274,Z440,Z440⟩,⟨(R u28 Z1291 28),Z5212,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2248,Z5801,Z2248,Z2248⟩,(R u57 Z2947 57)⟩,⟨⟨Z654,(R Z4790 u76 76),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5348 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2438 109),Z6723,(R u109 Z2438 109),(R u109 Z2438 109)⟩,(R u95 Z3257 95)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z913 82),Z4946,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1942,Z5557,Z1942,Z1942⟩,⟨Z2677,(R Z7168 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z314 7),Z3825,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u82 Z1107 82),Z5083,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5733,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2858,Z7482,Z2858,Z2858⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4466 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),(R (R Z5244 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2282 100),Z5842,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z695,(R Z4824 u76 76),Z695,Z695⟩,⟨Z1743,Z5379,Z1743,Z1743⟩,⟨(R Z2477 u64 64),(R Z6791 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3341⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3674,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z958,(R (R Z4982 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1987 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,(R Z7246 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z3863,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5122 u32 32) u96 96),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2183,Z5752,Z2183,Z2183⟩,⟨Z2878,Z7718,Z2878,Z2878⟩⟩,⟨⟨(R Z543 u76 76),Z4698,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5275,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u71 Z736 71),(R Z4857 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1789 u36 36),Z5413,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2506,Z6890,Z2506,Z2506⟩,Z3388⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z990 28),Z5014,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2023 71),(R (R Z5623 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2789 62),Z7299,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z367 71),Z3886,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1215,Z5180,Z1215,Z1215⟩,⟨Z2222,Z5777,Z2222,Z2222⟩,⟨(R Z2926 u116 116),Z7826,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z564,(R Z4753 u76 76),Z564,Z564⟩,⟨(R u95 Z1590 95),Z5309,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2394 126),Z6041,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3204 126)⟩,⟨⟨Z799,(R Z4883 u76 76),Z799,Z799⟩,⟨(R u100 Z1853 100),Z5457,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2581,Z6935,Z2581,Z2581⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3551,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z901 82),Z4919,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u109 Z1908 109),(R (R Z5515 u32 32) u96 96),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2658,Z7055,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨(R Z1074 u69 69),Z5052,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2075 100),(R (R Z5650 u32 32) u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2836,(R Z7442 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R (R Z1337 u89 89) u92 92),Z5221,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2255,Z5805,Z2255,Z2255⟩,(R u121 Z2961 121)⟩,⟨⟨Z664,(R (R (R Z4800 u32 32) u76 76) u96 96),Z664,Z664⟩,⟨(R u65 Z1695 65),Z5363,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2443 109),Z6731,(R u109 Z2443 109),(R u109 Z2443 109)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,(R (R Z4953 u32 32) u96 96),Z917,Z917⟩,⟨Z1951,Z5576,Z1951,Z1951⟩,⟨(R Z2687 u36 36),(R Z7186 u116 116),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u82 Z1114 82),Z5091,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2147,Z5737,Z2147,Z2147⟩,⟨Z2863,(R Z7586 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨(R (R u28 Z1416 28) u32 32),Z5261,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u109 Z2325 109),Z5846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u57 Z3030 57)⟩,⟨⟨Z701,(R (R (R Z4829 u32 32) u76 76) u96 96),Z701,Z701⟩,⟨(R u100 Z1750 100),Z5388,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2485,Z6835,Z2485,Z2485⟩,Z3355⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3690,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z967,(R (R Z4987 u32 32) u96 96),Z967,Z967⟩,⟨(R u7 Z1995 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2767 u125 125),(R Z7270 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z5126 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z5758,Z2188,Z2188⟩,⟨Z2888,(R Z7732 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u28 Z549 28),(R Z4734 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1510 62),Z5282,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),Z5863,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4862 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u100 Z1793 100),Z5428,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2518 57),Z6896,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3756,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u82 Z1008 82),Z5018,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z2053 u36 36),(R (R Z5634 u32 32) u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2803 126),Z7303,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z386,(R (R (R Z3997 u32 32) u76 76) u96 96),Z386,Z386⟩,⟨Z1227,Z5188,Z1227,Z1227⟩,⟨Z2230,Z5781,Z2230,Z2230⟩,⟨(R Z2930 u116 116),(R Z7838 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4761 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u95 Z1595 95),(R (R Z5314 u32 32) u96 96),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2420,(R Z6095 u116 116),Z2420,Z2420⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4888 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1862 100),Z5466,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2586 u18 18),(R Z6944 u116 116),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z905 82),Z4931,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1924,(R (R Z5519 u32 32) u96 96),Z1924,Z1924⟩,⟨(R (R Z2664 u116 116) u123 123),Z7070,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z295 u69 69),Z3805,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1079,Z5058,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5711,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2850,Z7469,Z2850,Z2850⟩⟩,⟨⟨Z476,(R (R Z4442 u32 32) u96 96),Z476,Z476⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5233,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R Z2267 u36 36),Z5810,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z678,(R Z4806 u76 76),Z678,Z678⟩,⟨(R u65 Z1703 65),Z5369,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,Z4960,Z941,Z941⟩,⟨Z1973,Z5583,Z1973,Z1973⟩,⟨Z2729,Z7197,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z5102 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z5741,Z2159,Z2159⟩,⟨Z2868,(R Z7683 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z517,Z4582,Z517,Z517⟩,⟨Z1455,Z5265,Z1455,Z1455⟩,⟨(R u109 Z2334 109),Z5850,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3071⟩,⟨⟨Z705,(R (R (R Z4834 u32 32) u76 76) u96 96),Z705,Z705⟩,⟨(R u100 Z1754 100),Z5404,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2493,Z6858,Z2493,Z2493⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z5002,Z976,Z976⟩,⟨(R u71 Z2010 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,Z7278,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5146,Z1182,Z1182⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨(R Z2902 u64 64),Z7807,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4742 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1521 u32 32),Z5299,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5869,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4866 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1805,(R (R Z5436 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨Z2058,(R (R Z5638 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u126 Z2812 126),Z7348,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4070 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),Z5197,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2238 u123 123),Z5785,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u109 Z632 109),(R Z4768 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R u95 Z1601 95) u96 96),Z5335,(R (R u95 Z1601 95) u96 96),(R (R u95 Z1601 95) u96 96)⟩,⟨(R u109 Z2429 109),Z6345,(R u109 Z2429 109),(R u109 Z2429 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4894 u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5471,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2619,Z6991,Z2619,Z2619⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z909 82),(R (R Z4939 u32 32) u96 96),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1929,Z5542,Z1929,Z1929⟩,⟨Z2670,Z7081,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1101 u18 18),Z5069,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2854,Z7474,Z2854,Z2854⟩⟩,⟨⟨Z486,(R (R Z4454 u32 32) u96 96),Z486,Z486⟩,⟨(R u28 Z1402 28),(R (R Z5240 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2273 100),Z5816,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z683,(R Z4812 u76 76),Z683,Z683⟩,⟨Z1729,Z5375,Z1729,Z1729⟩,⟨Z2463,Z6764,Z2463,Z2463⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z947,Z4975,Z947,Z947⟩,⟨Z1977,(R (R Z5601 u32 32) u96 96),Z1977,Z1977⟩,⟨Z2743,Z7240,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5117 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z5745,Z2166,Z2166⟩,⟨Z2874,Z7713,Z2874,Z2874⟩⟩,⟨⟨Z535,Z4614,Z535,Z535⟩,⟨Z1472,Z5270,Z1472,Z1472⟩,⟨(R (R u109 Z2344 109) u125 125),Z5855,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨(R u7 Z716 7),(R Z4849 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5408,Z1763,Z1763⟩,⟨Z2502,Z6885,Z2502,Z2502⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3713,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z5008,Z980,Z980⟩,⟨(R u71 Z2018 71),(R (R Z5619 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2781 62),(R Z7288 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1206 u32 32),Z5161,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2212,Z5773,Z2212,Z2212⟩,⟨Z2914,Z7818,Z2914,Z2914⟩⟩,⟨⟨(R u28 Z558 28),(R Z4747 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u126 Z1544 126),Z5304,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2388 126),(R Z6023 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z779 u32 32),(R Z4871 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1846 100),(R (R Z5440 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2550 121),Z6912,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3446⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,⟨Z1054,Z5040,Z1054,Z1054⟩,⟨(R u100 Z2067 100),(R (R Z5642 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2818 126),(R Z7390 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5204,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5796,Z2242,Z2242⟩,(R u57 Z2943 57)⟩,⟨⟨(R u109 Z644 109),(R Z4781 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u95 Z1605 95),(R (R Z5343 u32 32) u96 96),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨Z2433,(R Z6695 u116 116),Z2433,Z2433⟩,(R Z3237 u31 31)⟩,⟨⟨(R u65 Z853 65),(R Z4899 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5480,Z1894,Z1894⟩,⟨Z2629,Z7021,Z2629,Z2629⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z895 82),Z4911,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u109 Z1902 109),(R (R Z5511 u32 32) u96 96),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2651,Z7033,Z2651,Z2651⟩⟩,⟨⟨Z288,Z3786,Z288,Z288⟩,⟨(R Z1070 u69 69),Z5046,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2072,(R (R Z5647 u32 32) u96 96),Z2072,Z2072⟩,⟨Z2830,Z7438,Z2830,Z2830⟩⟩,⟨⟨Z452,Z4286,Z452,Z452⟩,⟨(R u28 Z1300 28),Z5216,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2249,Z5802,Z2249,Z2249⟩,(R u57 Z2948 57)⟩,⟨⟨Z655,(R Z4793 u76 76),Z655,Z655⟩,⟨(R u65 Z1689 65),(R (R Z5349 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2439 109),Z6725,(R u109 Z2439 109),(R u109 Z2439 109)⟩,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z914 82),Z4948,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1945,Z5572,Z1945,Z1945⟩,⟨Z2679,Z7171,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u82 Z1108 82),Z5085,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5734,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2859,(R Z7484 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z491,Z4514,Z491,Z491⟩,⟨(R u28 Z1410 28),(R (R Z5245 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2285 100),Z5843,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u57 Z3021 57)⟩,⟨⟨Z696,(R Z4825 u76 76),Z696,Z696⟩,⟨Z1744,Z5380,Z1744,Z1744⟩,⟨(R Z2478 u64 64),Z6807,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R (R Z4984 u32 32) u96 96),Z961,Z961⟩,⟨(R u7 Z1990 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z7247,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5123 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z5754,Z2185,Z2185⟩,⟨Z2879,(R Z7721 u116 116),Z2879,Z2879⟩⟩,⟨⟨(R Z544 u76 76),Z4706,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1500,Z5276,Z1500,Z1500⟩,⟨(R u62 Z2360 62),Z5860,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4858 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1790 u36 36),Z5414,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,Z6893,Z2507,Z2507⟩,Z3390⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3722,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z997 82),Z5015,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2030,(R (R Z5624 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u62 Z2790 62),Z7300,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z3974 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1220,Z5181,Z1220,Z1220⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨(R Z2927 u116 116),(R Z7828 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u28 Z565 28),(R (R (R Z4755 u32 32) u76 76) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u95 Z1591 95),Z5310,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2401,Z6043,Z2401,Z2401⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4884 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1855 100),Z5458,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2582 u18 18),Z6939,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z902 82),Z4921,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u109 Z1911 109),(R (R Z5516 u32 32) u96 96),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7061,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z292,Z3799,Z292,Z292⟩,⟨(R Z1075 u69 69),Z5053,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2076,(R (R Z5651 u32 32) u96 96),Z2076,Z2076⟩,⟨Z2838,Z7443,Z2838,Z2838⟩⟩,⟨⟨Z461,(R (R Z4318 u32 32) u96 96),Z461,Z461⟩,⟨Z1341,(R (R Z5222 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2258,Z5806,Z2258,Z2258⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,⟨⟨Z669,(R Z4802 u76 76),Z669,Z669⟩,⟨(R u65 Z1698 65),Z5366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6733,Z2444,Z2444⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z935,Z4955,Z935,Z935⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨(R Z2691 u36 36),Z7187,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,Z5092,Z1116,Z1116⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨Z2864,(R Z7628 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z503,Z4562,Z503,Z503⟩,⟨(R u28 Z1418 28),Z5262,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2326 109),Z5847,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u57 Z3031 57)⟩,⟨⟨Z702,(R (R (R Z4831 u32 32) u76 76) u96 96),Z702,Z702⟩,⟨(R u100 Z1751 100),Z5398,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2486,(R Z6837 u116 116),Z2486,Z2486⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z4988 u32 32) u96 96),Z969,Z969⟩,⟨(R u7 Z1996 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2769 u125 125),Z7273,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5138,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨Z2897,Z7798,Z2897,Z2897⟩⟩,⟨⟨Z551,(R (R (R Z4738 u32 32) u76 76) u96 96),Z551,Z551⟩,⟨(R u62 Z1518 62),Z5283,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2367 62),Z5864,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z746 71),(R Z4863 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),(R (R Z5432 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2535 121),Z6897,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3757,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5019,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2055 u36 36),(R (R Z5635 u32 32) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2806 126),(R Z7305 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,(R (R (R Z3998 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨(R Z1229 u96 96),Z5189,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2233,Z5782,Z2233,Z2233⟩,⟨(R u57 Z2933 57),(R Z7844 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4764 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u95 Z1597 95),Z5316,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2426,Z6109,Z2426,Z2426⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4890 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5467,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u82 Z2596 82),Z6985,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z906 82),Z4933,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1925,(R (R Z5520 u32 32) u96 96),Z1925,Z1925⟩,⟨(R Z2665 u123 123),Z7075,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z296 u69 69),Z3806,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1084,(R (R Z5060 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u121 Z2112 121),Z5712,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2851,Z7470,Z2851,Z2851⟩⟩,⟨⟨Z483,(R (R Z4446 u32 32) u96 96),Z483,Z483⟩,⟨(R u28 Z1396 28),(R (R Z5236 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2269,Z5812,Z2269,Z2269⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z679,(R Z4807 u76 76),Z679,Z679⟩,⟨(R u65 Z1704 65),Z5370,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2456,Z6753,Z2456,Z2456⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,Z4965,Z942,Z942⟩,⟨Z1974,Z5586,Z1974,Z1974⟩,⟨Z2735,Z7198,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5113,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z5742,Z2161,Z2161⟩,⟨Z2869,Z7705,Z2869,Z2869⟩⟩,⟨⟨Z518,Z4586,Z518,Z518⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨(R u109 Z2336 109),Z5851,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,Z5405,Z1755,Z1755⟩,⟨Z2498,Z6869,Z2498,Z2498⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3708,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z5005,Z977,Z977⟩,⟨(R u71 Z2012 71),(R (R Z5615 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2774 62),Z7283,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,Z5150,Z1195,Z1195⟩,⟨Z2200,Z5770,Z2200,Z2200⟩,⟨(R Z2904 u64 64),Z7811,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z555,(R Z4744 u76 76),Z555,Z555⟩,⟨(R u126 Z1533 126),Z5300,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5870,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,(R u62 Z3192 62)⟩,⟨⟨Z758,(R Z4867 u76 76),Z758,Z758⟩,⟨Z1808,(R (R Z5437 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u121 Z2544 121),Z6902,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,Z5037,Z1050,Z1050⟩,⟨Z2059,(R (R Z5639 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u126 Z2813 126),(R Z7381 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4082,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),Z5198,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2239 u123 123),Z5786,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u109 Z635 109),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R u95 Z1602 95) u96 96),Z5338,(R (R u95 Z1602 95) u96 96),(R (R u95 Z1602 95) u96 96)⟩,⟨(R u109 Z2430 109),(R Z6527 u116 116),(R u109 Z2430 109),(R u109 Z2430 109)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4896 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5472,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2620,Z7016,Z2620,Z2620⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z910 82),Z4941,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1931,Z5544,Z1931,Z1931⟩,⟨Z2671,Z7158,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),Z3821,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u18 18),Z5070,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5716,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2855,Z7478,Z2855,Z2855⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4457 u32 32) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1403 28),(R (R Z5241 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2274,Z5839,Z2274,Z2274⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z686,(R (R (R Z4813 u32 32) u76 76) u96 96),Z686,Z686⟩,⟨(R u100 Z1739 100),Z5376,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2465,Z6775,Z2465,Z2465⟩,Z3333⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z948,Z4977,Z948,Z948⟩,⟨(R u7 Z1981 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2744,Z7241,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5118 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z5748,Z2171,Z2171⟩,⟨Z2875,Z7714,Z2875,Z2875⟩⟩,⟨⟨Z538,Z4650,Z538,Z538⟩,⟨(R u95 Z1475 95),Z5271,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5856,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,(R (R (R Z3119 u92 92) u116 116) u123 123)⟩,⟨⟨(R u7 Z720 7),(R Z4850 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2503,Z6886,Z2503,Z2503⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨(R u28 Z987 28),Z5009,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2019 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),Z7289,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u32 32),Z5163,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2217,Z5774,Z2217,Z2217⟩,⟨Z2920,Z7822,Z2920,Z2920⟩⟩,⟨⟨(R u28 Z560 28),(R Z4748 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u126 Z1545 126),Z5305,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2390 126),Z6029,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3201 126)⟩,⟨⟨Z780,(R Z4873 u76 76),Z780,Z780⟩,⟨(R u100 Z1848 100),(R (R Z5441 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2551 121),(R Z6915 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3449⟩⟩,⟨⟨⟨Z268,Z3778,Z268,Z268⟩,⟨Z1056,Z5042,Z1056,Z1056⟩,⟨(R u100 Z2068 100),(R (R Z5643 u32 32) u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2821,(R Z7393 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4138 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5205,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z646 u69 69),(R Z4782 u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1659,(R (R Z5345 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2434,Z6713,Z2434,Z2434⟩,Z3245⟩,⟨⟨(R u65 Z856 65),(R Z4901 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u45 45),Z5490,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2632,Z7026,Z2632,Z2632⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z897 82),Z4914,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1903,(R (R Z5512 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2652,Z7038,Z2652,Z2652⟩⟩,⟨⟨Z289,Z3787,Z289,Z289⟩,⟨(R Z1072 u69 69),Z5049,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u100 Z2073 100),(R (R Z5648 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2831,Z7439,Z2831,Z2831⟩⟩,⟨⟨Z453,Z4298,Z453,Z453⟩,⟨(R Z1313 u18 18),Z5218,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2252,Z5803,Z2252,Z2252⟩,(R u121 Z2951 121)⟩,⟨⟨Z657,(R Z4796 u76 76),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5350 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2440 109),Z6726,(R u109 Z2440 109),(R u109 Z2440 109)⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z915 82),Z4949,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1948,Z5573,Z1948,Z1948⟩,⟨Z2681,Z7183,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z316 7),Z3827,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u82 Z1109 82),Z5088,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨Z2860,Z7485,Z2860,Z2860⟩⟩,⟨⟨(R Z492 u76 76),Z4525,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1414 28),(R (R Z5246 u32 32) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2291 u76 76),Z5844,(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u57 Z3022 57)⟩,⟨⟨Z699,(R (R (R Z4827 u32 32) u76 76) u96 96),Z699,Z699⟩,⟨Z1746,Z5381,Z1746,Z1746⟩,⟨(R Z2480 u64 64),(R Z6816 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3352⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3677,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z964,(R (R Z4985 u32 32) u96 96),Z964,Z964⟩,⟨(R u7 Z1992 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z7266,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5124 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z5755,Z2186,Z2186⟩,⟨Z2884,(R Z7728 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z545,Z4726,Z545,Z545⟩,⟨(R u62 Z1507 62),Z5280,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2362 62),Z5861,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z740 71),(R Z4859 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R (R Z5418 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3413⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3732,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z999 82),Z5016,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2044,(R (R Z5632 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u62 Z2792 62),Z7301,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3986 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1221,Z5184,Z1221,Z1221⟩,⟨Z2226,Z5779,Z2226,Z2226⟩,⟨Z2928,Z7829,Z2928,Z2928⟩⟩,⟨⟨(R u28 Z566 28),(R Z4758 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u95 Z1592 95),Z5311,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2407,Z6059,Z2407,Z2407⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4886 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1857 100),Z5459,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2584 u18 18),Z6941,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z903 82),(R (R Z4924 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u109 Z1914 109),(R (R Z5517 u32 32) u96 96),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7064,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z293,Z3801,Z293,Z293⟩,⟨Z1076,Z5054,Z1076,Z1076⟩,⟨Z2080,(R (R Z5652 u32 32) u96 96),Z2080,Z2080⟩,⟨Z2847,Z7461,Z2847,Z2847⟩⟩,⟨⟨Z472,(R (R Z4370 u32 32) u96 96),Z472,Z472⟩,⟨(R u28 Z1349 28),Z5229,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,Z5807,Z2261,Z2261⟩,Z2965⟩,⟨⟨Z675,(R Z4803 u76 76),Z675,Z675⟩,⟨(R u65 Z1700 65),Z5367,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,Z6744,Z2446,Z2446⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z4956,Z938,Z938⟩,⟨Z1971,Z5581,Z1971,Z1971⟩,⟨(R Z2692 u36 36),Z7191,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1126,Z5096,Z1126,Z1126⟩,⟨Z2154,Z5739,Z2154,Z2154⟩,⟨Z2865,Z7636,Z2865,Z2865⟩⟩,⟨⟨Z514,Z4574,Z514,Z514⟩,⟨(R (R u28 Z1419 28) u32 32),Z5263,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u109 Z2330 109),Z5848,(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R u57 Z3032 57)⟩,⟨⟨Z703,(R (R (R Z4832 u32 32) u76 76) u96 96),Z703,Z703⟩,⟨(R u100 Z1752 100),Z5401,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2487,Z6838,Z2487,Z2487⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R (R Z4989 u32 32) u96 96),Z970,Z970⟩,⟨(R u7 Z1997 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2770 u125 125),Z7274,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5141,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5760,Z2194,Z2194⟩,⟨(R Z2899 u64 64),(R Z7801 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4740 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u62 Z1519 62),Z5294,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2368 62),Z5866,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4864 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u100 Z1797 100),(R (R Z5433 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2538 121),Z6898,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3425⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3758,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1023,Z5020,Z1023,Z1023⟩,⟨(R Z2056 u36 36),(R (R Z5636 u32 32) u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2807 126),Z7306,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4010 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1230 u96 96),Z5190,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2236 u123 123),Z5783,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z2936 57),Z7845,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4765 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u95 Z1598 95),Z5321,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2427 u45 45),Z6111,(R Z2427 u45 45),(R Z2427 u45 45)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z811,(R Z4891 u76 76),Z811,Z811⟩,⟨(R (R u100 Z1867 100) u116 116),Z5468,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2607 u116 116),Z6987,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z907 82),Z4935,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1926,Z5538,Z1926,Z1926⟩,⟨Z2667,Z7078,Z2667,Z2667⟩⟩,⟨⟨(R Z298 u69 69),Z3808,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1098 u18 18),Z5062,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5713,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2852,(R Z7472 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z484,(R (R Z4450 u32 32) u96 96),Z484,Z484⟩,⟨(R u28 Z1397 28),(R (R Z5237 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2270 100),Z5814,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z680,(R Z4809 u76 76),Z680,Z680⟩,⟨Z1706,Z5372,Z1706,Z1706⟩,⟨Z2459,Z6760,Z2459,Z2459⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z4966 u32 32) u96 96),Z943,Z943⟩,⟨Z1975,(R (R Z5598 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2740,(R Z7200 u116 116),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5114,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,Z5743,Z2162,Z2162⟩,⟨Z2872,Z7707,Z2872,Z2872⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R Z1469 u31 31),Z5267,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u109 Z2339 109),Z5852,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z5406,Z1756,Z1756⟩,⟨Z2499,(R Z6879 u116 116),Z2499,Z2499⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),Z5006,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2013 71),(R (R Z5616 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2777 62),(R Z7285 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u32 32),Z5152,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨Z2912,(R Z7813 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u28 Z556 28),(R Z4745 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u126 Z1535 126),Z5301,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5871,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,(R u62 Z3193 62)⟩,⟨⟨Z762,(R Z4869 u76 76),Z762,Z762⟩,⟨Z1817,(R (R Z5438 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u121 Z2547 121),Z6909,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,Z5038,Z1051,Z1051⟩,⟨(R u100 Z2061 100),(R (R Z5640 u32 32) u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2815 126),Z7382,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4094,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),Z5202,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2240 u123 123),Z5787,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u109 Z638 109),(R Z4774 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u95 Z1603 95) u96 96),(R (R Z5341 u32 32) u96 96),(R (R u95 Z1603 95) u96 96),(R (R u95 Z1603 95) u96 96)⟩,⟨(R u109 Z2431 109),Z6529,(R u109 Z2431 109),(R u109 Z2431 109)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4897 u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2623,Z7017,Z2623,Z2623⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z911 82),Z4942,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1935,Z5547,Z1935,Z1935⟩,⟨Z2673,Z7163,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z308 7),Z3823,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u82 Z1103 82),Z5071,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2856,Z7479,Z2856,Z2856⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4458 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1404 28),(R (R Z5242 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),Z5840,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z689,(R Z4816 u76 76),Z689,Z689⟩,⟨(R u100 Z1740 100),Z5377,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2472,Z6782,Z2472,Z2472⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z950,(R (R Z4980 u32 32) u96 96),Z950,Z950⟩,⟨(R u7 Z1984 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2745,Z7243,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3861,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5120 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z5749,Z2175,Z2175⟩,⟨Z2876,(R Z7716 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R Z540 u76 76),Z4658,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1476 95),Z5272,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5857,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,(R (R Z3120 u92 92) u123 123)⟩,⟨⟨(R u7 Z723 7),(R Z4853 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),Z5410,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2504,Z6888,Z2504,Z2504⟩,Z3385⟩⟩,⟨⟨⟨Z162,Z3716,Z162,Z162⟩,⟨(R u28 Z988 28),Z5010,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2021 71),(R (R Z5621 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2786 62),(R Z7292 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3884,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1209,Z5176,Z1209,Z1209⟩,⟨Z2219,Z5775,Z2219,Z2219⟩,⟨Z2924,Z7823,Z2924,Z2924⟩⟩,⟨⟨(R u28 Z562 28),(R Z4749 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u126 Z1546 126),Z5307,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z783 u32 32),(R Z4874 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1849 100),(R (R Z5442 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2556,Z6925,Z2556,Z2556⟩,Z3454⟩⟩,⟨⟨⟨Z270,Z3780,Z270,Z270⟩,⟨Z1058,Z5043,Z1058,Z1058⟩,⟨(R u100 Z2069 100),(R (R Z5644 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2825,(R Z7432 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4179,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5206,Z1288,Z1288⟩,⟨Z2245,Z5799,Z2245,Z2245⟩,(R u57 Z2945 57)⟩,⟨⟨Z652,(R (R (R Z4786 u32 32) u76 76) u96 96),Z652,Z652⟩,⟨(R u1 Z1663 1),(R (R Z5346 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6715,Z2435,Z2435⟩,(R u95 Z3246 95)⟩,⟨⟨(R u82 Z891 82),(R Z4903 u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1897 u45 45),Z5494,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2633,Z7027,Z2633,Z2633⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z899 82),Z4915,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u109 Z1905 109),(R (R Z5514 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2655,Z7049,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,⟨(R Z1073 u69 69),Z5050,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z2074 100),(R (R Z5649 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2832,Z7440,Z2832,Z2832⟩⟩,⟨⟨Z456,Z4302,Z456,Z456⟩,⟨(R u82 Z1331 82),Z5219,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2254,Z5804,Z2254,Z2254⟩,(R u121 Z2952 121)⟩,⟨⟨Z663,(R Z4798 u76 76),Z663,Z663⟩,⟨(R u65 Z1694 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2441 109),Z6727,(R u109 Z2441 109),(R u109 Z2441 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3599,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z916 82),Z4951,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1949,Z5575,Z1949,Z1949⟩,⟨Z2684,Z7184,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z317 7),Z3828,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,(R (R Z5089 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2141,Z5736,Z2141,Z2141⟩,⟨Z2862,(R Z7488 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z493,Z4527,Z493,Z493⟩,⟨(R (R u28 Z1415 28) u32 32),Z5258,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u109 Z2323 109),Z5845,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u57 Z3029 57)⟩,⟨⟨Z700,(R (R (R Z4828 u32 32) u76 76) u96 96),Z700,Z700⟩,⟨(R u100 Z1749 100),Z5386,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2481,Z6832,Z2481,Z2481⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,(R (R Z4986 u32 32) u96 96),Z966,Z966⟩,⟨(R u7 Z1993 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u125 125),Z7267,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5125 u32 32) u96 96),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2187,Z5757,Z2187,Z2187⟩,⟨Z2885,Z7729,Z2885,Z2885⟩⟩,⟨⟨Z547,(R Z4733 u76 76),Z547,Z547⟩,⟨(R u62 Z1509 62),Z5281,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2364 62),Z5862,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z742 71),(R Z4861 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1792 100),Z5425,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3754,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1002,Z5017,Z1002,Z1002⟩,⟨(R Z2052 u36 36),(R (R Z5633 u32 32) u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2800 126),Z7302,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3990 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z5185,Z1224,Z1224⟩,⟨Z2228,Z5780,Z2228,Z2228⟩,⟨(R Z2929 u116 116),(R Z7832 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z599,(R Z4759 u76 76),Z599,Z599⟩,⟨(R u95 Z1594 95),Z5312,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2411,Z6071,Z2411,Z2411⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z808 u96 96),(R Z4887 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1859 100),Z5464,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2585 u18 18),Z6942,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z904 82),Z4927,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1920 u69 69),(R (R Z5518 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7069,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u69 69),Z3803,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1078,Z5056,Z1078,Z1078⟩,⟨Z2083,Z5710,Z2083,Z2083⟩,⟨Z2848,Z7463,Z2848,Z2848⟩⟩,⟨⟨Z473,(R (R Z4430 u32 32) u96 96),Z473,Z473⟩,⟨(R u95 Z1384 95),Z5231,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2264 u36 36),Z5809,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z677,(R Z4804 u76 76),Z677,Z677⟩,⟨(R u65 Z1701 65),Z5368,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2452,Z6748,Z2452,Z2452⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,Z4959,Z940,Z940⟩,⟨Z1972,Z5582,Z1972,Z1972⟩,⟨Z2719,Z7195,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z3835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨Z2157,Z5740,Z2157,Z2157⟩,⟨Z2866,Z7672,Z2866,Z2866⟩⟩,⟨⟨Z515,Z4578,Z515,Z515⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨(R u109 Z2332 109),Z5849,(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u57 Z3033 57)⟩,⟨⟨Z704,(R (R (R Z4833 u32 32) u76 76) u96 96),Z704,Z704⟩,⟨(R u100 Z1753 100),Z5403,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2489,Z6857,Z2489,Z2489⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z4990 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2007 71),(R (R Z5613 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),(R Z7276 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5145,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2196,Z5768,Z2196,Z2196⟩,⟨(R Z2900 u64 64),Z7802,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z553,(R Z4741 u76 76),Z553,Z553⟩,⟨(R u62 Z1520 62),Z5296,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5868,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z749 71),(R Z4865 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),(R (R Z5434 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2541 121),(R Z6899 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5025,Z1032,Z1032⟩,⟨(R u100 Z2057 100),(R (R Z5637 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2809 126),(R Z7341 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4058,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R (R Z5195 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2237,Z5784,Z2237,Z2237⟩,⟨(R u57 Z2938 57),(R Z7851 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z631,(R Z4766 u76 76),Z631,Z631⟩,⟨(R (R u95 Z1600 95) u96 96),(R (R Z5327 u32 32) u96 96),(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u109 Z2428 109),(R Z6343 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3211⟩,⟨⟨(R u1 Z823 1),(R Z4892 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5469,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2613,Z6988,Z2613,Z2613⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z908 82),Z4937,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1928,Z5540,Z1928,Z1928⟩,⟨Z2668,(R Z7080 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),Z3809,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1100,Z5067,Z1100,Z1100⟩,⟨(R u121 Z2117 121),Z5714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2853,Z7473,Z2853,Z2853⟩⟩,⟨⟨Z485,(R (R Z4451 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1398 28),(R (R Z5238 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2271,Z5815,Z2271,Z2271⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z681,(R Z4811 u76 76),Z681,Z681⟩,⟨Z1712,Z5373,Z1712,Z1712⟩,⟨Z2461,(R Z6762 u116 116),Z2461,Z2461⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,Z4973,Z945,Z945⟩,⟨Z1976,(R (R Z5599 u32 32) u96 96),Z1976,Z1976⟩,⟨Z2741,Z7201,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5116 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z5744,Z2164,Z2164⟩,⟨Z2873,Z7712,Z2873,Z2873⟩⟩,⟨⟨Z531,Z4610,Z531,Z531⟩,⟨(R Z1470 u31 31),Z5268,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5854,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4837 u32 32) u76 76) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z5407,Z1758,Z1758⟩,⟨Z2501,Z6884,Z2501,Z2501⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3712,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z979 28),Z5007,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2016 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2780 62),Z7286,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1205,Z5155,Z1205,Z1205⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨Z2913,(R Z7817 u116 116),Z2913,Z2913⟩⟩,⟨⟨Z557,(R Z4746 u76 76),Z557,Z557⟩,⟨(R u126 Z1536 126),Z5303,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z5872,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z771,(R Z4870 u76 76),Z771,Z771⟩,⟨(R u100 Z1845 100),(R (R Z5439 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2548 121),Z6911,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3445⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,⟨Z1053,Z5039,Z1053,Z1053⟩,⟨(R u100 Z2062 100),(R (R Z5641 u32 32) u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2816 126),Z7387,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4110,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u123 123),Z5788,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u109 Z641 109),(R Z4777 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u95 Z1604 95) u96 96),(R (R Z5342 u32 32) u96 96),(R (R u95 Z1604 95) u96 96),(R (R u95 Z1604 95) u96 96)⟩,⟨Z2432,(R Z6694 u116 116),Z2432,Z2432⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u65 Z849 65),(R Z4898 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u45 45),Z5479,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2625,(R Z7020 u116 116),Z2625,Z2625⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z912 82),Z4945,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨Z2675,Z7167,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z310 7),Z3824,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,(R (R Z5075 u32 32) u96 96),Z1106,Z1106⟩,⟨(R u121 Z2125 121),Z5732,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,(R Z7481 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4462 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1408 28),(R (R Z5243 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2279 100),Z5841,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u57 Z3019 57)⟩,⟨⟨Z692,(R Z4822 u76 76),Z692,Z692⟩,⟨(R u100 Z1741 100),Z5378,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2475 u64 64),Z6789,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,(R (R Z4981 u32 32) u96 96),Z952,Z952⟩,⟨(R u7 Z1986 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z7244,Z2757,Z2757⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R Z5121 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5750,Z2177,Z2177⟩,⟨Z2877,Z7717,Z2877,Z2877⟩⟩,⟨⟨(R Z541 u76 76),Z4662,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1487 95),Z5273,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5858,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R (R (R Z3121 u92 92) u116 116) u123 123)⟩,⟨⟨(R u71 Z733 71),(R Z4854 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1788 u36 36),Z5412,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2505,Z6889,Z2505,Z2505⟩,Z3386⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3718,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨(R u71 Z2022 71),(R (R Z5622 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2787 62),Z7296,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z366 71),Z3885,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z5178,Z1212,Z1212⟩,⟨Z2220,Z5776,Z2220,Z2220⟩,⟨(R Z2925 u116 116),(R Z7825 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4750 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1547 u96 96),Z5308,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2393 126),Z6031,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3203 126)⟩,⟨⟨Z788,(R Z4875 u76 76),Z788,Z788⟩,⟨(R u100 Z1851 100),Z5454,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2560,Z6928,Z2560,Z2560⟩,Z3456⟩⟩,⟨⟨⟨Z286,Z3782,Z286,Z286⟩,⟨Z1064,Z5044,Z1064,Z1064⟩,⟨Z2070,(R (R Z5645 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2826,Z7436,Z2826,Z2826⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4262 u32 32) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u28 Z1289 28),(R (R Z5209 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2246,Z5800,Z2246,Z2246⟩,(R u57 Z2946 57)⟩,⟨⟨Z653,(R Z4789 u76 76),Z653,Z653⟩,⟨(R u1 Z1666 1),(R (R Z5347 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z6716,Z2437,Z2437⟩,(R u95 Z3247 95)⟩,⟨⟨(R u82 Z892 82),(R (R Z4908 u32 32) u96 96),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u109 Z1899 109),Z5495,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2634,(R Z7029 u116 116),Z2634,Z2634⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41781 ok41781)
