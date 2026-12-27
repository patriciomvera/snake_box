import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 8781623067663315697738) (lf 90117)) (node (lf 88521223381137) (lf 8855247889082935050268) (lf 88521223381137) (lf 88521223381137)) (node (lf 401441) (lf 1026919678201331764) (lf 401441) (lf 401441)) (node (lf 1153045214430691488) (lf 1130500273559961622) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981128999074) (lf 9150395800859894513704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119860593516738) (lf 9150566947541339553850) (lf 119860593516738) (lf 119860593516738)) (node (lf 69826438324327) (lf 1130525564072607792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117108257235091) (lf 6641530511643681980440) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390243469) (lf 1116985074618548264) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 9150666041026793046100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140754200461528) (lf 666609716033650700) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 7969714099905612644488) (lf 9150422813661565763608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 9150620983040286703660) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1144050653250650218) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512599404548) (lf 8043618185729653817398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13134550210374361710628) (lf 137999044706330) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647199) (lf 1035920280117379083) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 8855274917277769089064) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 1116994970223198266) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 138003608223824) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957885309074) (lf 7895963151853741735960) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243495) (lf 819749697295401004) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631447) (lf 1144031961552863318) (lf 122609976631447) (lf 122609976631447)) (node (lf 1810621) (lf 7231979437793722482700) (lf 1810621) (lf 1810621))) (node (node (lf 120409073885339) (lf 8412679151501408124952) (lf 120409073885339) (lf 120409073885339)) (node (lf 434217) (lf 8855256909476329340980) (lf 434217) (lf 434217)) (node (lf 14832738461) (lf 1130525561388253192) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 8781442900588476366880) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 8855464061865049227292) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 9371909859828724056118) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 1130534359092019232) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 954865381221548043) (lf 5436088337) (lf 5436088337)) (node (lf 96768366002312) (lf 8855392010868080934952) (lf 96768366002312) (lf 96768366002312)) (node (lf 101553901350691461298487312) (lf 8855473095452583051340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175186096) (lf 8191029983444245594120) (lf 16175186096) (lf 16175186096))) (node (node (lf 117657945956498) (lf 8486276976612030644248) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695672361) (lf 8855355984270085161004) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 8486529217773582450784) (lf 14564384981) (lf 14564384981)) (node (lf 17249067257) (lf 720657309608706068) (lf 17249067257) (lf 17249067257))) (node (node (lf 88521223397525) (lf 1026904285038542872) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559979) (lf 918833287144243252) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195735) (lf 1130507969470382092) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309863) (lf 765702103586127908) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (node (lf 1368103) (lf 8412490009113151242280) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 1130525563401519142) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 102266125508770) (lf 9371927866530652176424) (lf 102266125508770) (lf 102266125508770)) (node (lf 8043744303020015894674) (lf 1008922871877861460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 8781505937789120135176) (lf 2007269) (lf 2007269))) (node (node (lf 1677893641) (lf 9150395792063801491480) (lf 1677893641) (lf 1677893641)) (node (lf 1080961228892078224) (lf 8412697176895033917484) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272217) (lf 9150621013826612281444) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 8191327227616722354196) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 8486258964412544385052) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 963869283418030132) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 1103478675661520916) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 972874282441506864) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548871) (lf 3293521) (lf 1071975465952804952) (lf 548871)) (node (lf 88521156264080) (lf 8264961085922410414108) (lf 88521156264080) (lf 88521156264080)) (node (lf 1614019) (lf 1035926877456089140) (lf 1614019) (lf 1614019)) (node (lf 6913024067) (lf 137998776270870) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663461) (lf 7822239234749645635624) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1008908578226700346) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332567638062) (lf 134702925742142) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 86321931657349) (lf 8043483061248158040088) (lf 86321931657349) (lf 86321931657349)) (node (lf 792728653582860428) (lf 9372062974519473537064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 8412724221582542372950) (lf 1761367) (lf 1761367)) (node (lf 140754200461528) (lf 8781316788803793485836) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 972865490711117960) (lf 8855355973274968883224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307581975) (lf 1144008871808679980) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1130484879457419272) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 7969759136447480545306) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 954848890023739420) (lf 55528088969251) (lf 55528088969251)) (node (lf 117111747289283) (lf 9150422830154240180278) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 1130534358689366042) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 837768490630152203) (lf 1695889) (lf 1695889)) (node (lf 3288670217) (lf 7896125290236420390952) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 954875278302806092) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 1130534362850115672) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 756688307395821592) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 8043618180232095678508) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 909804095912099852) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119859250954395) (lf 9371909843336049639448) (lf 119859250954395) (lf 119859250954395)) (node (lf 8120606761) (lf 7822257255745224917044) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 1130484879725854732) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 8191210140623480274976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 8855473069064303984668) (lf 125906229469349) (lf 125906229469349)) (node (lf 1892547) (lf 9371927874227233570870) (lf 1892547) (lf 1892547)) (node (lf 66527500754985) (lf 1130507971080994852) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 102261695397895) (lf 11879456909) (lf 11879456909)) (node (lf 58827831877675) (lf 8265105207707556298792) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 1117004865827848268) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7969714090555602108424) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 9371720692151699734552) (lf 1253401) (lf 1253401)) (node (lf 62125695639569) (lf 8265096202707324796972) (lf 62125695639569) (lf 62125695639569)) (node (lf 136904298930391) (lf 1035951066711900256) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018081) (lf 738671709728833556) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 1035911484293300248) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004373065261210) (lf 8043735278220454035508) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202833862863) (lf 1103503963892465676) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260715) (lf 972867686445547556) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 9371720700947792756776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979607107) (lf 9150503897146556252218) (lf 58829979607107) (lf 58829979607107)) (node (lf 876589) (lf 1130507971483648042) (lf 876589) (lf 876589))) (node (node (lf 1220629) (lf 1080989262411497483) (lf 1220629) (lf 1220629)) (node (lf 26941055131661) (lf 8855446054063609479208) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 8486529211176512684116) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 972852293282758664) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 7822239225953552613400) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959840787) (lf 8486511174787770613804) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1144039658134257764) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7010483406417541988374) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 8486276978811053899804) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 8412697181293080428596) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457315872) (lf 1130514567077117972) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244351) (lf 882809987549134910) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 7527109337371195686940) (lf 1335331) (lf 1335331)) (node (lf 1663171) (lf 1080962874132480052) (lf 1663171) (lf 1663171)) (node (lf 15369789603) (lf 1130491477735243802) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 837755296490422283) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288670247) (lf 819747498272145448) (lf 3288670247) (lf 3288670247)) (node (lf 5436448781) (lf 1026922976736215098) (lf 5436448781) (lf 5436448781)) (node (lf 132507192058063) (lf 138001460822078) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 702645111867277336) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 8486529212276024311894) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105595) (lf 6493974566855176880140) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 8265096191712208519192) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752183446) (lf 7527091336166825705524) (lf 12752183446) (lf 12752183446)) (node (lf 14832853205) (lf 1130493675550572552) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 855768598575562778) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 9371927859933582409756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609413) (lf 918834386655871030) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 1130500274231050272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 98963160465415) (lf 1140957193) (lf 1140957193)) (node (lf 97318121824421) (lf 8855355982071061905448) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 9371927886321861476428) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 5460866824533992112136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 6641602569237720039448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226795) (lf 9371783753541599313964) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 9150612001129799385178) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358887647) (lf 8191327223218675843084) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888236565) (lf 9371927857734559154200) (lf 18143888236565) (lf 18143888236565)) (node (lf 991257) (lf 8486340042399976734772) (lf 991257) (lf 991257)) (node (lf 52232909938767) (lf 1130491476795719692) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490077) (lf 7969876233336327274528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692565637) (lf 1116978477548781596) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909059) (lf 8855464076158700388406) (lf 15503909059) (lf 15503909059)) (node (lf 66528037642281) (lf 1130534359360454692) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 792721505079361672) (lf 1035940071326973963) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 90068884478223274941366282) (lf 8855401018067335692328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 8265105231896812109908) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 6272640657369000624136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48929945346069) (lf 7822230218754297856024) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849705) (lf 8855392013067104190508) (lf 132503030849705) (lf 132503030849705)) (node (lf 136903762043033) (lf 1080987063388291168) (lf 136903762043033) (lf 136903762043033)) (node (lf 3187075) (lf 7969849205141493235732) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 1143997876692402200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 954862084163272756) (lf 12685107373) (lf 12685107373)) (node (lf 140202699579599) (lf 1103464382010146836) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211569) (lf 792726999885283370) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 100617059377319) (lf 7822230227550390878248) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233317385788735498) (lf 954865382698156090) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 827469) (lf 1130522265135022122) (lf 827469) (lf 827469))) (node (node (lf 46732801155093) (lf 126450951569419) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 8855464068462118993960) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522401300) (lf 9371972926716181774420) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 84122774184073) (lf 8486322012608304431128) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 9371954890327439704108) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224209946) (lf 1080990361923174502) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 7969849206241004863510) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 6715425576528734748700) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 9371927873127721943092) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025179297) (lf 1130525562193559572) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 8191327250706466537534) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8412553052910864777244) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9372026952319524274228) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1130500273828397082) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 1035913683047514123) (lf 647185) (lf 647185)) (node (lf 7046766631) (lf 8043618178033072422952) (lf 7046766631) (lf 7046766631)) (node (lf 112713499443340) (lf 1035930175990972474) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773452495) (lf 1130522267282505802) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 6641584554839210524696) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 8855247897879028072492) (lf 7449485359) (lf 7449485359)) (node (lf 14967054551) (lf 9371972927815693402198) (lf 14967054551) (lf 14967054551)) (node (lf 2105565) (lf 765688909446594572) (lf 2105565) (lf 2105565))) (node (node (lf 85232590957988797898440714) (lf 8855392002071987912728) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120623157) (lf 8264961099116549947444) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1130507969201946632) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7010555469509138186272) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 8855446047466539712540) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369543813) (lf 954863183674900534) (lf 15369543813) (lf 15369543813)) (node (lf 15504007335) (lf 1103500666699710496) (lf 15504007335) (lf 15504007335))) (node (node (lf 2214731785) (lf 837769590141796359) (lf 2214731785) (lf 2214731785)) (node (lf 792726454291169416) (lf 8265096200508301541416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 1026932872340865100) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 7969660047360073564168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118207768879251) (lf 7895981166252251250712) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 8265060173910305767468) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 1080983764853407834) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061709118554302) (lf 7010456383720266088468) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1279039888305635348) (lf 8855446045267516456984) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629418) (lf 9371783757939645825076) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 1130496974353940492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 1071944679627030560) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421958) (lf 3309935) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412490009117514285188) (lf 7822194198753371848744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613961) (lf 9150620988537844842550) (lf 1613961) (lf 1613961)) (node (lf 7449960523) (lf 1130514568285077542) (lf 7449960523) (lf 7449960523))) (node (node (lf 1812127763) (lf 1035944469373550603) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 8486484150990983086120) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 9150548947436481200212) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 7969786148149640167432) (lf 2056403) (lf 2056403))) (node (node (lf 1677910025) (lf 8412526029114077249560) (lf 1677910025) (lf 1677910025)) (node (lf 132503030800529) (lf 8486466138791496826924) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885013) (lf 9372026976508780085344) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 909808493958610964) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 6641584557038233780252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 8043744285419708792884) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621446862) (lf 1130491477332590612) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3424565) (lf 7231979457584931782704) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 8412526037910170271784) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300482) (lf 963872581952913466) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929895) (lf 1130507971886301232) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 131948912394247) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915460059301) (lf 8855473075661373751336) (lf 103915460059301) (lf 103915460059301)) (node (lf 117112149942421) (lf 9371981933915436531796) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954912905) (lf 9371765728147973521432) (lf 88520954912905) (lf 88520954912905)) (node (lf 134153036538004) (lf 9150611975841031946284) (lf 134153036538004) (lf 134153036538004)) (node (lf 122610379350171) (lf 9372026979807314968678) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 972859988790345750) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 8264952078723155656732) (lf 53328528777241) (lf 53328528777241)) (node (lf 1144019321196298414) (lf 8855446060660679245876) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013431976714764448) (lf 1130491477466808342) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178821) (lf 8191327254005001420868) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 999917870841004112) (lf 155653)) (node (lf 123705863938201) (lf 9150395794262824747036) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926021586976) (lf 8855464075059188760628) (lf 175926021586976) (lf 175926021586976)) (node (lf 1859683) (lf 1130507970141470742) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981531660455) (lf 9371756729744811786280) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 138000521297968) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516339626131) (lf 6862891440528599253016) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915728511117) (lf 1144006672785424424) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 8855419057754612645974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17181909236) (lf 7969660049559096819724) (lf 17181909236) (lf 17181909236))) (node (node (lf 972865490711134356) (lf 9371783742546483036184) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4228309031) (lf 9371981911925203976236) (lf 4228309031) (lf 4228309031)) (node (lf 120410684874907) (lf 9372063014101892137072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7969714100451206758426) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106663500726404) (lf 3440987) (lf 106663500726404) (lf 106663500726404)) (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 13758931139) (lf 8412553067204515938358) (lf 13758931139) (lf 13758931139)) (node (lf 125909316706469) (lf 1130522264061280282) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 1080956277062172683) (lf 647215) (lf 647215)) (node (lf 2751766537) (lf 9150422822457658785832) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 1144016568390074426) (lf 5436465227) (lf 5436465227)) (node (lf 1144046262788145326) (lf 16845176912) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 7822230218758660702340) (lf 8264898033328603856920) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 14430134423) (lf 9372026971011221946454) (lf 14430134423) (lf 14430134423)) (node (lf 1153058959936684220) (lf 7453340366678639755276) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 120409073868947) (lf 963853890255241240) (lf 120409073868947) (lf 120409073868947)) (node (lf 434201) (lf 9150404814656219037748) (lf 434201) (lf 434201)) (node (lf 8265136760400524181660) (lf 137997836943368) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244315) (lf 7231979448788838760480) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 9150611967044938924060) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 8486484158687564480566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1130494776941264932) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219409) (lf 981886979388424199) (lf 5436219409) (lf 5436219409)) (node (lf 96768365985928) (lf 9150539916047970631720) (lf 96768365985928) (lf 96768365985928)) (node (lf 12396716473473078771728) (lf 9150621000632472748108) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140753663541424) (lf 5903651732698609958920) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 963870386017198226) (lf 774702705905336344) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7583703085) (lf 9150503889449974857772) (lf 7583703085) (lf 7583703085)) (node (lf 136903762043093) (lf 1026943867457142880) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249067249) (lf 7969714097152671875092) (lf 17249067249) (lf 17249067249))) (node (node (lf 88521223397517) (lf 8855464059666025971736) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559963) (lf 8855355988668131672116) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862875) (lf 1130514566540247052) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 792723701350400036) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11342585993) (lf 3424627) (lf 11342585993) (lf 11342585993)) (node (lf 56628540153895) (lf 774711501998358568) (lf 56628540153895) (lf 56628540153895)) (node (lf 50032947060803) (lf 9372026953419035902006) (lf 50032947060803) (lf 50032947060803)) (node (lf 925803) (lf 137999850209318) (lf 925803) (lf 925803))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 102266259726498) (lf 8412724196293774934056) (lf 102266259726498) (lf 102266259726498)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7969903241739952013320) (lf 2007253) (lf 2007253))) (node (node (lf 48929945329673) (lf 9371756720948718764056) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959857203) (lf 981879283881033772) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930329) (lf 9371981942711529554020) (lf 136904298930329) (lf 136904298930329)) (node (lf 3416479) (lf 8781623037976501747732) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 8855193845887406506012) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 9150548929844295155764) (lf 8523341879) (lf 8523341879)) (node (lf 53332689952801) (lf 1130500273425743892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 972874283515314224) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 123156108116120) (lf 819740901202378780) (lf 123156108116120) (lf 123156108116120)) (node (lf 13624713411) (lf 8855473082258443518004) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 1130522263792844822) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552966797) (lf 756688302966505483) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782949) (lf 7896026211044618059816) (lf 2751782949) (lf 2751782949)) (node (lf 5167996997) (lf 8855446063959214129210) (lf 5167996997) (lf 5167996997)) (node (lf 110621361578709332299202606) (lf 138001460625470) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516339658901) (lf 8264843990133075312664) (lf 99516339658901) (lf 99516339658901)) (node (lf 846773498580123788) (lf 6715425585324827770924) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775720983) (lf 8855446079352376918102) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 7969669056758351577100) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 9150503878454858579992) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 9150666019036560490540) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130485978969063432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 7969786158045244817434) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 9371783759039157452854) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788124324) (lf 1130493677161185312) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1695919) (lf 1008905279020367883) (lf 1695919) (lf 1695919)) (node (lf 7046832169) (lf 8412634124301227360296) (lf 7046832169) (lf 7046832169)) (node (lf 7449731147) (lf 9150548943038434689100) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 138003608305758) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447000599) (lf 8855193843688383250456) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 8412553061706957799468) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 9150593986731289870426) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 8781559983183671934988) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 981886983818403986) (lf 8265123213309972791320) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120606745) (lf 8043618184630142189620) (lf 8120606745) (lf 8120606745)) (node (lf 69825498701911) (lf 1103464381473275916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391773) (lf 855771897110446112) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 125905424130181) (lf 9150620974244193681436) (lf 125905424130181) (lf 125905424130181)) (node (lf 1761487) (lf 1008906379203444790) (lf 1761487) (lf 1761487)) (node (lf 66528037642341) (lf 1130514568150859812) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 102261695397899) (lf 10805715081) (lf 10805715081)) (node (lf 58827831894059) (lf 8412679160297501147176) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 1144026463994724428) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 8191075019440519381000) (lf 811091) (lf 811091))) (node (node (lf 18143619768341) (lf 6715425574329711493144) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 8412670155297269645356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509721) (lf 8855473106447699329120) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248952545) (lf 7969741118750436147220) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223348365) (lf 8855473066865280729112) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126003273486385306) (lf 8265096207105371308084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245099727) (lf 1130525561656688652) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 792724800862027814) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 6715425583125804515368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 8265096210403906191418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925797) (lf 1130511270018580522) (lf 925797) (lf 925797))) (node (node (lf 46732801122323) (lf 1117018059967332359) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 9150593959243499175976) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522515988) (lf 1026937270387376212) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147479) (lf 8781623031379431981064) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 7896026202248525037592) (lf 5972959257) (lf 5972959257)) (node (lf 1482805) (lf 1008900881645305900) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 774704904928591900) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 8486484157588052852788) (lf 140200551866551) (lf 140200551866551)) (node (lf 1585320401457250336) (lf 134700107169812) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 972881979022901310) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 7822257242551085383708) (lf 2617548835) (lf 2617548835)) (node (lf 1728707) (lf 1116991671688314932) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453707908) (lf 954848888546885643) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663433) (lf 8855256902879259574312) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167947789) (lf 8855464078357723643962) (lf 5167947789) (lf 5167947789)) (node (lf 132507192058031) (lf 1130534361105285182) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 9150287705672744402968) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 8043591158634331406380) (lf 3288719403) (lf 3288719403)) (node (lf 122610110882003) (lf 1026938369899003990) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056413) (lf 7010483400919983849484) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 8412670144302153367576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12282282134) (lf 7822239241346715402292) (lf 12282282134) (lf 12282282134)) (node (lf 14832853197) (lf 1130494775062216712) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 7969903251635556663322) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 8412724189696705167388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758931077) (lf 9150503894947532996662) (lf 13758931077) (lf 13758931077)) (node (lf 13208400238713586335782) (lf 1130507970812559392) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 2214731789) (lf 98963160465419) (lf 2214731789) (lf 2214731789)) (node (lf 92919941079177) (lf 9150503887250951602216) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 1008918473831350348) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 6124949611188743929864) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546408279848181766) (lf 6715389545532692463640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 1035947768177016922) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358756543) (lf 972854492306014220) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18143888236557) (lf 8412724187497681911832) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120508441) (lf 837768493851426868) (lf 8120508441) (lf 8120508441)) (node (lf 69825364451415) (lf 1130493675819008012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 8191237162221244547104) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 6641602578033813061672) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909071) (lf 9150611981338590085174) (lf 15503909071) (lf 15503909071)) (node (lf 13282160193960349040680) (lf 1130496976098770982) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1204243) (lf 1008922871206674439) (lf 1204243) (lf 1204243)) (node (lf 90068884532267570048622602) (lf 9150548923247225389096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 8412679184486756958292) (lf 14295916739) (lf 14295916739)) (node (lf 2056437) (lf 6494001586253917896712) (lf 2056437) (lf 2056437))) (node (node (lf 18143619768329) (lf 7896017195049270280216) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318390276241) (lf 9150539918246993887276) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 1117015860944126048) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 855765300040679444) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 9150666008041444212760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 8855392017465150701620) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708973774) (lf 1130485979774369812) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244337) (lf 8781442906086034505770) (lf 3244337) (lf 3244337)))) (node (node (node (lf 24740152582149) (lf 3506553) (lf 24740152582149) (lf 24740152582149)) (node (lf 127005338443943) (lf 7896017203845363302440) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813212455107) (lf 8855392020763685584954) (lf 113813212455107) (lf 113813212455107)) (node (lf 827437) (lf 1130525563669954602) (lf 827437) (lf 827437))) (node (node (lf 46731190509573) (lf 1080990361923141643) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390292645) (lf 9150611973642008690728) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237843) (lf 1035944469642133588) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280507029) (lf 819738702179123224) (lf 119307280507029) (lf 119307280507029)) (node (lf 1387137825643986964) (lf 8486529189186280128556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 1117019159479009382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 8191210135125922136086) (lf 3293449) (lf 3293449))) (node (node (lf 2214846493) (lf 6862999529118679597084) (lf 2214846493) (lf 2214846493)) (node (lf 139650796044470) (lf 8412724202890844700724) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490593) (lf 1103512760522489876) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506497) (lf 972881980096708670) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 837755299711893532) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130507970409906202) (lf 7047258181) (lf 7047258181))) (node (node (lf 253963) (lf 85769020735499) (lf 253963) (lf 253963)) (node (lf 57727112241161) (lf 8412553059507934543912) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960038027404) (lf 8855473085556978401338) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203773452463) (lf 1130525565817438282) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 6715371531134182948888) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154468903) (lf 9150395803058917769260) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 9150621006130030886998) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105533) (lf 7969786150348663422988) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897410068490) (lf 9150539907251877609496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450601) (lf 8412535051706494795828) (lf 450601) (lf 450601)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 792721500716531744) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 9371954881531346681884) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1103503965234642976) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 1035927976698888203) (lf 3288473609) (lf 3288473609)) (node (lf 96768366002340) (lf 8412670153098246389800) (lf 96768366002340) (lf 96768366002340)) (node (lf 62128917192781) (lf 8855464088253328293964) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363505) (lf 5903633718300100444168) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782161559) (lf 8043555118842196099096) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 8412634126500250615852) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1144034160576118874) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061709118423230) (lf 7969687075554907602964) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1279039888305635340) (lf 9150593950447406153752) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629402) (lf 8043699249423435006004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424664121374) (lf 1103478675124649996) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 972865487422292000) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907717) (lf 3342703) (lf 9731907717) (lf 9731907717)) (node (lf 8412526037914533249156) (lf 7895981175048344272936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1777801) (lf 1080963973644107830) (lf 1777801) (lf 1777801)) (node (lf 7449960491) (lf 134701315129382) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 116555346771979) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 981877084857778216) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14430134419) (lf 9150566961834990714964) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 792708308187611144) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 8486313005409049673752) (lf 48929945346057) (lf 48929945346057)) (node (lf 797232803100295312) (lf 963864885371519020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564368537) (lf 9372063005305799114848) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 7969903248337021779988) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615890572) (lf 6715371533333206204444) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 1144036915530088654) (lf 1103473178103300116) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3359035) (lf 7969849220534656024624) (lf 3359035) (lf 3359035)))) (node (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 8486313014205142695976) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263389532354) (lf 8265123232001670463546) (lf 113263389532354) (lf 113263389532354)) (node (lf 69826572574827) (lf 1130514568956166192) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83418980840616371454885892) (lf 131948912394251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 95119232770189) (lf 9150620980841263448104) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1080980466318524500) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394325) (lf 7822257240352062128152) (lf 119307817394325) (lf 119307817394325)) (node (lf 134152566636692) (lf 9371972904725949218860) (lf 134152566636692) (lf 134152566636692)) (node (lf 121510733439131) (lf 9372063008604333998182) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 8191327228716233981974) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 8412526031313100505116) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 9150593965840568942644) (lf 516145) (lf 516145)) (node (lf 9445746397716005191840) (lf 1130493676490096662) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162443) (lf 972888576092667978) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 1071975465952673872) (lf 286725)) (node (lf 123705863938193) (lf 6863008536317934354460) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 9150611980239078457396) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652258) (lf 6863008542915004121128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 8412724206189379584058) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1130534360165761072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670547) (lf 7822122132363240767512) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915460010125) (lf 9150666016837537234984) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 9150566962934502342742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754200461528) (lf 8191020978444014092300) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 972861642219094152) (lf 8265060162915189489688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228309015) (lf 1080958476085968940) (lf 4228309015) (lf 4228309015)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7969732114849716273178) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 1017906985415508131) (lf 8265096193911231774748) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14295802051) (lf 837769593363054646) (lf 14295802051) (lf 14295802051)) (node (lf 134155788370116) (lf 1130525562596212762) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81605370723245044590002182) (lf 981879282806915079) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046766629) (lf 9371783751342576058408) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 9372026955618059157562) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 138004682096720) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 8412471985918548705304) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 9371765739143089799212) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 9372062999808240975958) (lf 14967038103) (lf 14967038103)) (node (lf 2089087) (lf 7969849200743446724620) (lf 2089087) (lf 2089087))) (node (node (lf 102265051635858) (lf 8855401009271242670104) (lf 102265051635858) (lf 102265051635858)) (node (lf 991285) (lf 9371765743541136310324) (lf 991285) (lf 991285)) (node (lf 1826911) (lf 1130534357481406472) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 855771895499833376) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 9371972895929856196636) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 981884781439172662) (lf 1695939) (lf 1695939)) (node (lf 66528037642343) (lf 1130496975964553252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 1400875) (lf 9371900844932887904296) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078755344) (lf 9371981929517390020684) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17181843632) (lf 7969687068957837836296) (lf 17181843632) (lf 17181843632))) (node (node (lf 117659959230615) (lf 8855211858086892765208) (lf 117659959230615) (lf 117659959230615)) (node (lf 62125695672337) (lf 9371864818334892130348) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441764505) (lf 8855464099248444571744) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249067233) (lf 8191075026037589147668) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914654638235) (lf 9150611964845915668504) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 9150503893848021368884) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 134699570298892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 8781442902787499622436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11342651529) (lf 3506547) (lf 11342651529) (lf 11342651529)) (node (lf 88858040197222780681601030) (lf 8855211866882985787432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 9372062982216054931510) (lf 58829979623499) (lf 58829979623499)) (node (lf 876645) (lf 1130534359494672422) (lf 876645) (lf 876645))) (node (node (lf 14161240211) (lf 1035953265466703883) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 8486511172588747358248) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9150593983432754987092) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007221) (lf 972852292208951304) (lf 2007221) (lf 2007221))) (node (node (lf 5972893717) (lf 6863008534118911098904) (lf 5972893717) (lf 5972893717)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 1080989262411546724) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 5903651740395191353366) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 9150341751067296202780) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 9371909858729212428340) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1103486372243030036) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 8781623053369664536624) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 123156108116112) (lf 9150404801462079504412) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161584323) (lf 9150620987438333214772) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130525562327777302) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 1035911484024225803) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 22542605918217) (lf 8264961092519480180776) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 9371954898024021098554) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 1130522266477199422) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108525703317) (lf 8412417942723020161048) (lf 117108525703317) (lf 117108525703317)) (node (lf 846771849111306380) (lf 6862999537914772619308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856315822162) (lf 9150593984532266614870) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 7896161310237346398232) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465886920854) (lf 9372062976718496792620) (lf 104465886920854) (lf 104465886920854)) (node (lf 9224371956382669815962) (lf 1130488177992351752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 7231979445490303877146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 963856089278496796) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 8043699250522946633782) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1130494776672829472) (lf 1892455) (lf 1892455))) (node (node (lf 13825851536) (lf 1026919677798285323) (lf 13825851536) (lf 13825851536)) (node (lf 57727649128457) (lf 8486421100596199784488) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 981896876067078220) (lf 7449862223) (lf 7449862223)) (node (lf 7584211025) (lf 1130534363252768862) (lf 7584211025) (lf 7584211025))) (node (node (lf 84022336846697872777953286) (lf 9150341748868272947224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 837764095804915756) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 8486529214475047567450) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 972854491232206860) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119859250946194) (lf 8412697165899917639704) (lf 119859250946194) (lf 119859250946194)) (node (lf 335897) (lf 8264979113515059462196) (lf 335897) (lf 335897)) (node (lf 69825498701903) (lf 1130485979237498892) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 8781505950983259668512) (lf 3440925) (lf 3440925)))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 9371981903129110954012) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892559) (lf 9150593966940080570422) (lf 1892559) (lf 1892559)) (node (lf 62129454227497) (lf 137999715794980) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456905) (lf 1080966172666970123) (lf 11879456905) (lf 11879456905)) (node (lf 58827831861283) (lf 8486466136592473571368) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107619411) (lf 9150666036628746534988) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 6125057697579801018376) (lf 811059) (lf 811059))) (node (node (lf 13745439023113) (lf 6862999526919656341528) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 8486457131592242069548) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711885015) (lf 9150621011627589025888) (lf 16711885015) (lf 16711885015)) (node (lf 1157564758855909600) (lf 7010555462912068419604) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 103914654638221) (lf 1080947480969691160) (lf 103914654638221) (lf 103914654638221)) (node (lf 1126004372998013082) (lf 8412670159695316156468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 140202699612375) (lf 137998105378828) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326251) (lf 8781505954281794551846) (lf 3326251) (lf 3326251)))) (node (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 6862999535715749363752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 8412670162993851039802) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925773) (lf 1130514568553513002) (lf 925773) (lf 925773))) (node (node (lf 29139004497941) (lf 1117018059967332363) (lf 29139004497941) (lf 29139004497941)) (node (lf 24741897609229) (lf 8486529186987256873000) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544182333624451366932) (lf 8855464092651374805076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893705) (lf 8264961083723387158552) (lf 5972893705) (lf 5972893705)) (node (lf 3557187621) (lf 8855446056262632734764) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 9372026978707803340900) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 8191075027137100775446) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 981883681927544884) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401054597152) (lf 137998642053140) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309887) (lf 104460584615998) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 8043618171436002656284) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 1144013269855191092) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 1008892084880637959) (lf 253969) (lf 253969)) (node (lf 57727649128487) (lf 9150404808059149271080) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 9150611983537613340730) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 1130534361507938372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339626117) (lf 9371648634557661675544) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719399) (lf 8412526040109193527340) (lf 3288719399) (lf 3288719399)) (node (lf 14564384979) (lf 8855464093750886432854) (lf 14564384979) (lf 14564384979)) (node (lf 2056381) (lf 7969714092754625363980) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 8486457120597125791768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104465886920854) (lf 7896026217641687826484) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832853149) (lf 1130496974085505032) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 972862187813601306) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552483) (lf 8486511165991677591580) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369674949) (lf 9371864823832450269238) (lf 15369674949) (lf 15369674949)) (node (lf 16040911075) (lf 1130514567882424352) (lf 16040911075) (lf 16040911075))) (node (node (lf 3288473613) (lf 1080962874132037643) (lf 3288473613) (lf 3288473613)) (node (lf 97318121824393) (lf 9371864816135868874792) (lf 97318121824393) (lf 97318121824393)) (node (lf 1827023) (lf 9150593979034708475980) (lf 1827023) (lf 1827023)) (node (lf 62129856716849) (lf 5534689829625983565832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279781031942) (lf 7527046284777389129752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 7896125292435443646508) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 8855473103149164445786) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203773386943) (lf 5903633724897170210836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 8486511163792654336024) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 69825364451407) (lf 1103473177566429196) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 972865486348484640) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3260783) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6641602578041397330052) (lf 6715389554328785485864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200178882) (lf 1035927976967716918) (lf 126458200178882) (lf 126458200178882)) (node (lf 13282196226605860044840) (lf 1130500274633703462) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1543675923) (lf 1008922871206674443) (lf 1543675923) (lf 1543675923)) (node (lf 90068884532267569981440010) (lf 9371909852132142661672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 963886875604074580) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 747672311913824264) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 8043591147639215128600) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833321) (lf 8043744281021662281772) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930389) (lf 1144037459111002208) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 8781505944386189901844) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 9372026936926361485336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 9150539922645040398388) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621479638) (lf 1130488178797658132) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309873) (lf 855777394668585002) (lf 3309873) (lf 3309873)))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875314855) (lf 8043591156435308150824) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410416455883) (lf 8043744288718243676218) (lf 120410416455883) (lf 120410416455883)) (node (lf 630829) (lf 138000118644778) (lf 630829) (lf 630829))) (node (node (lf 46732801187861) (lf 1117019159478976523) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915728511147) (lf 9371972902526925963304) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 8855473099850629562452) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929289) (lf 8855256894083166552088) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996881045) (lf 1026915280154820652) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765570287405265141786) (lf 1144040757645885542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 855766399552307222) (lf 3326217) (lf 3326217))) (node (node (lf 6509830175) (lf 7822230220953321111580) (lf 6509830175) (lf 6509830175)) (node (lf 139650796044462) (lf 8486511179185817124916) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 1130534358286712852) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522881) (lf 8781650082664010203198) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 8855274910680699322396) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 7527109351664846848054) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253959) (lf 1080949679992307723) (lf 253959) (lf 253959)) (node (lf 3288670245) (lf 8486340035802906968104) (lf 3288670245) (lf 3288670245)) (node (lf 990904631520952460) (lf 9371981919621785370682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144046262788341966) (lf 138002266128458) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 6641530511650192507012) (lf 7527028270378879615000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 7527091331768779194412) (lf 4228243499) (lf 4228243499)) (node (lf 14564384919) (lf 9371981935014948159574) (lf 14564384919) (lf 14564384919)) (node (lf 2007261) (lf 792710507210866700) (lf 2007261) (lf 2007261))) (node (node (lf 102814874558611) (lf 8043744270026546003992) (lf 102814874558611) (lf 102814874558611)) (node (lf 450585) (lf 8486322028001467220020) (lf 450585) (lf 450585)) (node (lf 14832804045) (lf 137997836746760) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7969786161343779700768) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 963870382929657910) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387704486) (lf 1130525562998865952) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5435957257) (lf 1080963973643681803) (lf 5435957257) (lf 5435957257)) (node (lf 792726454291169416) (lf 8486457129393218813992) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12396644407632502292496) (lf 9150611993433217990732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17181843694) (lf 7010438362724686807048) (lf 17181843694) (lf 17181843694))) (node (node (lf 118209782145171) (lf 8264916047727113371672) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288703017) (lf 8486421102795223040044) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769369) (lf 9372026973210245202010) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099197104318) (lf 6493974571253223391252) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1279038238836817932) (lf 9371954879332323426328) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814563866) (lf 8265060178308352278580) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658228184424395685918) (lf 1130500272888872972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 1071944679627227168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 8043555127638289121320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564237449) (lf 1116992771199942710) (lf 14564237449) (lf 14564237449)) (node (lf 7181262891) (lf 137999850012710) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 1080980466318344203) (lf 10403094675) (lf 10403094675)) (node (lf 95669055742114) (lf 8855419032465845207080) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 137455329886418) (lf 8781442887394336833544) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 5972893719) (lf 810731502924365848) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328744) (lf 9150548925446248644652) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136903762026649) (lf 1035953265735155812) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293443) (lf 972858889278717972) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 8264898035527627112476) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 8412679166894570913844) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 8781505959779352690736) (lf 3391803) (lf 3391803)))) (node (node (node (lf 81000834017453136196747268) (lf 3359103) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800968704162) (lf 810740299017388072) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 119860593524939) (lf 981886980462428218) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856929871) (lf 138000521101360) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321931657363) (lf 139646433312779) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915460059277) (lf 9371981909726180720680) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307415701) (lf 1117009263874359380) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121032793) (lf 7231790286609372577804) (lf 8121032793) (lf 8121032793))) (node (node (lf 119307817394313) (lf 8043618169236979400728) (lf 119307817394313) (lf 119307817394313)) (node (lf 1098981675319459988) (lf 1035922479409578028) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245066955) (lf 1117024657037197418) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 8781623039076013375510) (lf 3293453) (lf 3293453))) (node (node (lf 6509830169) (lf 8486313007608072929308) (lf 6509830169) (lf 6509830169)) (node (lf 516129) (lf 9371954894725486215220) (lf 516129) (lf 516129)) (node (lf 1153045214564941984) (lf 1130494776001740822) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195211) (lf 8191327257303536304202) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 8781650096957661364312) (lf 548869)) (node (lf 123705863905425) (lf 7527091322972686172188) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033730115) (lf 9371972909123995729972) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 134700241387542) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 7527091329569755938856) (lf 1384489) (lf 1384489)) (node (lf 5436448843) (lf 8486511182484352008250) (lf 5436448843) (lf 5436448843)) (node (lf 110620845065368920025317422) (lf 1130514569895690302) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 7895909108658213191704) (lf 117110136283283) (lf 117110136283283)) (node (lf 846773498580123812) (lf 9372026945722454507560) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834291348) (lf 9371927891819419615318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712106200) (lf 666609717644263436) (lf 16712106200) (lf 16712106200))) (node (node (lf 972865490711134344) (lf 8412634115505134338072) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691307031) (lf 1116987273641803820) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675162) (lf 1103463281693196296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 7453250302382673575962) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 8855274924974350483510) (lf 15369543875) (lf 15369543875)) (node (lf 134155788370084) (lf 137999044902938) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 1433745) (lf 1433745)) (node (lf 57727112224777) (lf 7822338313941447966760) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 9372062984415078187066) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712428351662) (lf 1103503968992739416) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7822230220957885309060) (lf 8486258962213521129496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 999917878962176150) (lf 1008926170412744794) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826438225983) (lf 855760901994168332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857237680274) (lf 9150548914451132366872) (lf 119857237680274) (lf 119857237680274)) (node (lf 3557105689) (lf 7527109350565335220276) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034775) (lf 1103463281961631756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 7969849211738563002400) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 1035913683316555804) (lf 99517145063557) (lf 99517145063557)) (node (lf 1761475) (lf 9150566945342316298294) (lf 1761475) (lf 1761475)) (node (lf 62129454243881) (lf 1130500274499485732) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10805715085) (lf 1035930175722176523) (lf 10805715085) (lf 10805715085)) (node (lf 32438747504683) (lf 8043744278822639026216) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728595) (lf 1080976068272013388) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7010483398720960593928) (lf 974931) (lf 974931))) (node (node (lf 117659959222418) (lf 9150359763266782461976) (lf 117659959222418) (lf 117659959222418)) (node (lf 7583703081) (lf 7896161321232462676012) (lf 7583703081) (lf 7583703081)) (node (lf 15101272279) (lf 9150612004428334268512) (lf 15101272279) (lf 15101272279)) (node (lf 17249018097) (lf 6493992585651732906004) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 9371972893730832941080) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004373065261226) (lf 7896161325630509187124) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 140202833862871) (lf 137998105182220) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244331) (lf 855774096133701668) (lf 3244331) (lf 3244331)))) (node (node (node (lf 756688309946753156) (lf 3539315) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 88859811084653856798556166) (lf 9150359772062875484200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 8043699252721969889338) (lf 58829979639883) (lf 58829979639883)) (node (lf 876621) (lf 1130500274902138922) (lf 876621) (lf 876621))) (node (node (lf 945840594210685075) (lf 125351439925259) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 26941055131685) (lf 1008898682622050344) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 9371954912317672259668) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 8191327221019652587528) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797321) (lf 7527091320773662916632) (lf 2214797321) (lf 2214797321)) (node (lf 3959840803) (lf 8412724198492798189612) (lf 3959840803) (lf 3959840803)) (node (lf 9150593986187843240088) (lf 1117018059967381604) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3514795) (lf 7969687076654419230742) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 8265123228703135580212) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315920) (lf 1130507970007253012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162431) (lf 1071953475720249392) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 123156108083344) (lf 9371765730346996776988) (lf 123156108083344) (lf 123156108083344)) (node (lf 15235326147) (lf 9371981916323250487348) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130534358420930582) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 810733698323546123) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727112241189) (lf 8412535045109425029160) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 1130525565012131902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190661) (lf 8486204919017992585240) (lf 99516071190661) (lf 99516071190661)) (node (lf 846773498580074636) (lf 7527082324569524437036) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511432038939215151126) (lf 9371954913417183887446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 7969687071156861091852) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 8043735262827291246616) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183462) (lf 6863008549512073887796) (lf 12752183462) (lf 12752183462)) (node (lf 15101305051) (lf 1130491476527284232) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 7969849208440028119066) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3293535) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8265123215508996046876) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295867589) (lf 8486421108292781178934) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616103) (lf 1130496975696117792) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 1035926877187244043) (lf 1187857) (lf 1187857)) (node (lf 7046766601) (lf 918826690074476584) (lf 7046766601) (lf 7046766601)) (node (lf 1695947) (lf 9150566957436944203852) (lf 1695947) (lf 1695947)) (node (lf 7584210993) (lf 138004682096744) (lf 7584210993) (lf 7584210993))) (node (node (lf 84023517438318590189256710) (lf 9371702677753190219800) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 9150422824656682041388) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 1026940568922259546) (lf 48934106603545) (lf 48934106603545)) (node (lf 1720444884026638398) (lf 1071933684510752780) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 9150566928849641881624) (lf 1286173) (lf 1286173)) (node (lf 991273) (lf 8412553066105004310580) (lf 991273) (lf 991273)) (node (lf 69825498701855) (lf 1130488178260787212) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473693) (lf 882793493264105504) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3539307) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 1080949679992946716) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 1026920777712959542) (lf 1892567) (lf 1892567)) (node (lf 66527500738601) (lf 1130525563267301412) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 1116994970222805003) (lf 11879587985) (lf 11879587985)) (node (lf 90067113590792198824411146) (lf 963862686348263464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 9372062994310682837068) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 738665112659066888) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 7527082313574408159256) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 954857686116761644) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384921) (lf 9371981940512506298464) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 1116976278525526040) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107381) (lf 8486457135990288580660) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 1130534357749841932) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 972868785957175334) (lf 3178801) (lf 3178801)))) (node (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 100616656707747) (lf 7527082322370501181480) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385855918090) (lf 8486457139288823463994) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 925741) (lf 138000118448170) (lf 925741) (lf 925741))) (node (node (lf 46731190542357) (lf 1144039658134208523) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 1026913081131565096) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 9150611997831264501844) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 8412535036313332006936) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187605) (lf 9150593961442522431532) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275482) (lf 9372063007504822370404) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 855766397941694486) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 9371720694350722990108) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 9150566944242804670516) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025212065) (lf 1103503964429336596) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 1071961172301447230) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8264979100320919928860) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 9150666023434607001652) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130496975293464602) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 385041) (lf 1026906483658555403) (lf 385041) (lf 385041)) (node (lf 2751782921) (lf 9371765736944066543656) (lf 2751782921) (lf 2751782921)) (node (lf 120960038027460) (lf 9371972912422530613306) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203907735727) (lf 138002265931850) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 6346436649659320827928) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228259887) (lf 810742498040643628) (lf 4228259887) (lf 4228259887)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105589) (lf 738667311682322444) (lf 2105589) (lf 2105589))) (node (node (lf 85232590957989897477251082) (lf 954846691000483864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 450613) (lf 8043600170231632674868) (lf 450613) (lf 450613)) (node (lf 15101305045) (lf 1130500272620437512) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 8191327230915257237530) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063587) (lf 1008892085552283676) (lf 99517145063587) (lf 99517145063587)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 137999447359520) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1144013269854748683) (lf 5435957261) (lf 5435957261)) (node (lf 97318121808009) (lf 7896161319033439420456) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 8486529206778466173004) (lf 1958095) (lf 1958095)) (node (lf 7584161873) (lf 6051198663690790535176) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 8043699245025388494892) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 9371981937213971415130) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061709118554334) (lf 7969669061156398088212) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 18143888187405) (lf 1008889886529028120) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 9150422829054728552500) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 1130494775330652172) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 87967910199328) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113757855906) (lf 7527046293573482151976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1777861) (lf 8855473083357955145782) (lf 1777861) (lf 1777861)) (node (lf 13282196226605860028456) (lf 1130507971215212582) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1812111379) (lf 1026937269984591883) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 8412697174696010661928) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698602707) (lf 8855401042256591503444) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 7010555456314998652936) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 8264952076524132401176) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 8412679162496524402732) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493337) (lf 9150666047623862812768) (lf 123709622493337) (lf 123709622493337)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615939724) (lf 9372062965723380514840) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 9371900851529957670964) (lf 12685058205) (lf 12685058205)) (node (lf 1144037465621479630) (lf 1103469879568367636) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391797) (lf 972870984980430890) (lf 3391797) (lf 3391797)))) (node (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360931) (lf 8264952085320225423400) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410282221763) (lf 8412679170193105797178) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 1144040757645852683) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318390292621) (lf 1035920280386322472) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 9150621005030519259220) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394327) (lf 9150404799263056248856) (lf 119307817394327) (lf 119307817394327)) (node (lf 134153036538020) (lf 8855464070661142249516) (lf 134153036538020) (lf 134153036538020)) (node (lf 122610379350219) (lf 9150666050922397696102) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 8781505945485701529622) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 8043591149838238384156) (lf 2214830105) (lf 2214830105)) (node (lf 139650796011694) (lf 1008905279691817012) (lf 139650796011694) (lf 139650796011694)) (node (lf 1153045214564942040) (lf 1130488178931875862) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3547567) (lf 999906875724660804) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 9371783744745506291740) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7822257256844736544822) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1130514567479771162) (lf 6778560549) (lf 6778560549))) (node (node (lf 385055) (lf 1116978477548142603) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 837761896781660200) (lf 26940786647049) (lf 26940786647049)) (node (lf 120960037978252) (lf 1080966172667363386) (lf 120960037978252) (lf 120960037978252)) (node (lf 1144046262788341934) (lf 1130534361910591562) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822122132367603810436) (lf 7822176175558769311768) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 14967038163) (lf 1117010363385987158) (lf 14967038163) (lf 14967038163)) (node (lf 2007229) (lf 8781442889593360089100) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 8265105198911463276568) (lf 120407060603027) (lf 120407060603027)) (node (lf 991287) (lf 819754095341912116) (lf 991287) (lf 991287)) (node (lf 14832803997) (lf 1130522262853320712) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 792721502327144480) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 1026906484061798428) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 9150548930943806783542) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 137999447556128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 918836583665713159) (lf 3288604689) (lf 3288604689)) (node (lf 92919873962120) (lf 954855487093506088) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396716465226540220432) (lf 1035940071595622476) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140753663541424) (lf 7969669054559328321544) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 100065759912082) (lf 8412490000317058220056) (lf 100065759912082) (lf 100065759912082)) (node (lf 26941055115281) (lf 918828889097732140) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709622509781) (lf 9372063002007264231514) (lf 123709622509781) (lf 123709622509781)) (node (lf 1148555359906676926) (lf 7010483405318030360596) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1279039888305586188) (lf 8486529178191163850776) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414162721943142426) (lf 8412634130898297126964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658223678075989245982) (lf 1103486371706159116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 747687705076613156) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11342520453) (lf 3359091) (lf 11342520453) (lf 11342520453)) (node (lf 8412526040113757855876) (lf 8264916056523206393896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14497120392) (lf 1144014369366818870) (lf 14497120392) (lf 14497120392)) (node (lf 61030076604459) (lf 1130522264866586662) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 1035945568885194763) (lf 14161191059) (lf 14161191059)) (node (lf 102266259734699) (lf 9150566937645734903848) (lf 102266259734699) (lf 102266259734699)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 7969849198544423469064) (lf 2040053) (lf 2040053))) (node (node (lf 2214797333) (lf 8855247886883911794712) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026295952) (lf 9371909854331165917228) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711950553) (lf 8855473108646722584676) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 999880487445594132) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 8412471988117571960860) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 8486466143189543338036) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1130496974890811412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 7969903263730184568880) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (node (lf 1035923583082487970) (lf 8855247895680004816936) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 119860459299010) (lf 8855419042361449857082) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574823) (lf 1130522265537675312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 6198808653873847435288) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915728511141) (lf 1080956277062713384) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 1144030862041235540) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264484952) (lf 7453151215494289850380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 720660063086346376) (lf 8412553050711841521688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1098981675319459988) (lf 8855473077860397006892) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245066907) (lf 1144046255204073578) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 6493974574551758274586) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 810733701947621404) (lf 6509830161) (lf 6509830161)) (node (lf 4228259873) (lf 8486529193584326639668) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214564909216) (lf 1130496975025029142) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260747) (lf 972888577166475338) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p38847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da63b490c8a19b09d431e50cb8eca38a2864c7110e1a1b5c36986250e0210c42138b8716ca2d0c23f84651d3d2d8638986d90da62d825b9c0cb00cd2d8621a84fe8ecb1c3c38681ac8e5f12d42ed45138a2643143978b790eca1da675486fd1d5d1d9636b852916e618f413a8a610766158449f472f8a261c345b0870b16f60f6c8648ead0e5e21f444187690eca203440d90cb0a5215242b185550be22d5c49f8b4b1c821bc4266850f029613aa865c7110da61c12864c70d16c21c2c5bd87110da616cc5ab90c78a921c12289c70d16c21c2c5bd8b670b523ab428980ab0bad4316387870b07e5430e38790c18e1642f619c83f496e71c2c5bd83db16e61bbc5ba86810e5621f43b4880d0e1a2d8438a86d307620e9449f8b1506f203a40899093169542a63a1868f0e7117ae371842f0b3a13fa289c5130bd60fc284ec2210db9424636f85590e011d9e3b38872903f0194160476383f217a22f5d09116f2144c59583db16ce169484e87630a5214dc29e8b4b127e133c85490970276279c25a85eb0b9a0fbc5b080ad031e018485e87690fb6207c85fc3bb0d9e15ba85ec7a9037203a40c245eb96ce1b8c1ed85a516f6175c85a859110fa140427f876901d210bc3d48833037e2cec24885ea8ec72cac3b183f5066a0ec449f90bb82760e4a3b1c5cd0ba20fbc5b08763015942de041849e8ec7169485b85e9106a1d8c3d583a5075e0ec458a8a61127e019409d854f030a03a408589e72173063c0dc50b783e207f449f813b0a9e01840c350b58dce1cb23ebc87b0fad42c61eb810b213f1b941bc509d8a26426c39a8733213a1af45bb509d8cc62dd2848d09d21322d5c5b385a50ab22d2c84881fd213d424626485290bd220d43b1880f09d6424484fc565127d427684c86df0a26426c3998704a1370fd405585d8a133153438350918dbe03a407780f113ce424458a451387b62d9c2d2909d163e0fac5bd90990a261da443e872d0e5e1b1c3738b7921622d2c85a85290aa224fc0fe909f213617a285ad09d163e0fac5bd83db0b4a144c3b4887d0e5a1b9c5bc872f215e2ddc33d8b74a15f1b7c85750b18dbe150c5ba867b16ee42be3a38700a13f1b7c27580e901de03c44f38b1507a60de2289cb67213a2c7c1f4909907d616944068833213e17a40f881fb03fa42a44f3893f169604ec85881830a2615448578b790dca42ce1d28b14a16303a408584eb162a131c85783a50dbe2de2857c70f0dba42841e981a10796088c16e509f96ce14a484f8b4b0a6e2de4383c6df0e0d427e84c8b67213e42a60fd81fd13ce425c49f509fa132133c419909d163e0fac5b385a50bd6427c850c4b50bad427e371870f0dba14a43d485910a0213fc0748045081e427c85089e707a604141e582230045428607487a9214206fa853d05900454286248842f1675427e0c581a10372279a84cd09d163e0fac5bd870f07b62d9c2d28b570bb2175437884b10e5a21f444087690ec61ea44068833104242645a584d10b22162c0c581a113ce07ec0dc86e30bd203a42948500a13314ac84c509d96ce16941c0839f16f2429c4f381fb21522d5c84f83f70e660e5c58a90a1079e1b7c84e8705212a03a42948b4b215b17a426488372157204427550a996ce429c4f381fb073e2de42d290a121520e5c58a50a9879e1b7c1c083db0aa2427438280e90e822dec1fb86f3066221f41e5876903161ea40dc50a7873e2de41cb839d162a428c49f50a5807e0962379c6f30e59428e1e9810b213942861ce893ea13f02ac1f685d8a13b1b7c1bc509b901e21ec41a5099899213ac27485e90bce03a40f881fb13ce0f4c84c81d5031606842b78b60a13316542d08b611676121480650978dc6133c2a2859f021a140284ac6e302260de2849c4cb09d542461eb837890c7218c368508f8f5a20464388810a11b207c43f87a8a1171b7c3815089904e20ec3f1508790fe207a842c0cf06b5420e2b786d1104621c44315081901a205e43f881687931c3c1e447d990e21f6283fc01d003e185a83ec22306660b7283dc33105b541e619782dca0ef21bc4388836a0eb1b8431250738e821c0a838c3c90796086c837c33105b941b610d82f905b541ae292851f01cd41a606682b700cd40d62089034a0cf12bc2088480a0cb05bc06d811ca0c7418c832863f0c96330a832cccd0c823302831ccbd1976191465b47098e921c22830c34b0f7221dc3e743cb8e1e0f2a82fc4b50a4a174a3f3c8770fcd417642b8798a0b70f3c1bb5059843a1b7282bc4b10901415606581750411414e35e86c5065a414625c80aca09f037c270504d8b32126a825c6db0a4d412625184c0a08f103420786dc905721dc415504581b6047a821c599093d41062af8708a07f1b7c382503d8e161c3c651503b90ee200a81cc0ff206f08ec0115035895e11e2819cd9b0ad63682818c6e5049218aa290c253047e008a289c5210a26060a817c6d90daa40b62d083d90e4540ae2d08722a0530ccc16f5027843e0b6a41fc87b107d409636c86d520471664391502184ea0e4a80fc63b201d4076435901b90fe21f280cc0e5034d405e80b8ce30a5a342a80bc5310a6e335a80ac4d309aa008a809d0130cd22bfc1248c10a027404458c824914c94046122824f14fd403e10f832f050940362d384cd0ad9402e1cf83af1525) (ReplayFast.packedGroup 6 0x440e4348784a203100470847d58f0e4174096475f8ebe1f5287fc2a91b1943f6035806d1c2d43ee70c81e51c0143e60e590d4a1ef25744af867b12c543d643b8792a1e3012c01580b902a6435e02890cb814a1e9686b876a84bf215c3d2400984be002438a870f0e1643a418390c986620fd2863c315009a1c3c38580a50f0a1d5c1f987bd07020992586d0e3114b0e041f9425f8e1e1c2c598825f218e00241808e85114a369405d82fb1cee399410b90f1161a0c4c52e870f0e16432c1f98e65009a0e041c9826521920b2e16587b8a19706bc10448a5a18e002417d8e771cca085c8788b0d035e27bc7148a5d06023a14189825f041201340a481751c1e432c1c381e51149097e12f8e40a1e3431c00483011d0a43b41488e64a1db1c3c3858b30961b431c00483011d0a2c346d282a921da0524863825f1c8243bc71490c507022c346d2804900120c0474282fb1cee0c4c87887510f261ee48718e650716383c86590f383ca04b2878d0ed218a431c00483011d0a2c346d280bb04be3904387870b0ed643243c850eda18a0e04863800906023a145868da50092097c72082fb1cee0c4c52e870f0e160fd419a8e650526438c3dc875121d943be0e189eea1db0aa405d80490ed608240e58df50052058402850c9809205240b78051005237d2586c70f0e160fcc863800906023a1401f825f1c8243b4732829105f639dc10b804d062601b452e82e50e221c3436983810726095c0ba82651c52019c3dc87bb048a1d443aa8eaf0e061afc86487cf0f421f141688b0d20aa072c0458df508fa418c06b8e9f08ca065404a834b0d723a92586c70f0e162c32876ca5d066a086415980ad089a09fa12fd0c700120c0412f50eb90ee1ee286fc8790f41431e004905fa1d22dc638a870f06160c3c198809c94bb1c3c38590cc92930c3c04ec21b05c500260a88e77013a2dc48748e8505d2373c06381511cee2dc48748e85013a0ba46e782e71ca200fc04681cb1bea070c7148949035e00224a4c16502c23aa422d8da4801302740a88e7716e243a474282e91b9e0b9c728803f011a072c6fa831300da035c4a480091c1e012c0f290c7025a1e5c3ab8785014a1ffc74f897d89463a92004c949013a054473b8b7121d23a141748dcf05ce394401f808d012200243ff8e9f0ad63ab4292870f0e1a1c2c58685da8fff1c3483340098e1a002452e475b814a1e840ccc8790f05002674282e91b9e072c6fa80d709060c4c03687110e1a3a9436184a30012437c756897d0ffe1d6c3d2819905920d0c69c497d80da1c3c386846f059225f4101905e801306543d087a50eaa1d6c3c187ff014a002423550e98e1e1c2c873c32b07e92526387870b07ea0cac4a48e84a18f1c3c3858381070e0fe419a8e6496e339042008b5f06563a125afc70f16ab1c2c1fa4b31866a0fd24f7c70f0e1a06a249dc7510ed60142452c12d04ca1e6442b87be8a2704b402882cd8f260b2e43b876a813b1c3c38583f5013a0cd41958e6505223a1204ec09d02a239dc03687110e1e1c3438586d30a2622945b18b29059a0b2c1f983f50702029c05583350656399474282650f7a1d5c3c290e5080239044f78b55027624ec10783b1218e2d924f7c70b0e1a229428485db1d5a297c052894981863a92289c5130e221c3c38586d307e60fd405380ab06563a1487284011c8227bc5af813b1292083c1d890c7171927be385870f1662095c714818f13de1c3428485db1d5a169c2b58b711d3e080c240801f02814396387870b07ea0cd41c983f28c4b03047524513a1ca1894289870f0e160fcc1fa838107160c441988e651cee013410b826500da1eec3aa87c50cca0b42872c09d0e1e1c343858e0f21ce3ab41fa80ab0662176c73b850921ca432e06980d92195439e707809d0e1e1c342d990dd0ad638a40d6815101a639dc872c04b0e1e1c2c1f983f507020c4419a81351cca1e6c10b826521c31d7c3e050dd8e1a2972586c0ab07e91e461fa841d866a0e4a1bec7c1014a1d7c3c4425f88023a1212bc70f0e1a436a0a8c70f01f70cc416f409da1c24374720809d1c52079470786250a260a1c0a880fb02de04fc1c58e6505160a5c7288da500862dca07dc2870e2a1b4c07d83790453095c00c825e81f71c54387870d0da603ea0a8c28703ca383c38a870f0e1a1b4c00b801d01b6096407dce5106fa08b458981911619027686e8e41013a026c04a86250a261c3c38681a9035a07040d781c3002e007406980e11bea373c707802f00ee1ddc3bd87510eae1d3c3c890e1050e0964728822d045203e407d801502a2053420e8ea91b4a117474a50e18e1e1c2c87083f4a1bb1c3c38681dd03be4372871c21704c9438604f809d01361c3c386870b01560cd419890df1cca39dc75682170bb6175c28483f3070209943dd87bf0eaa1d6c3e28799059e438471481ad01a6038406e8e0f1bea077c0988e4102a217c475450e18e221c3436981e50322383c28d813b0e0a24ec1d88b64a1bf1c3c38681ed03d243767078e2921b703840d650d9814a1f3c86bc8770f01435601e808c94bf1c342548a5da0ce3a7a52dc70d0e161b645348a5d122e16cc2d48a5b14be152c29350d3843209f2868c335219f086413f50cd814e0fd280ec6e70e561da680e86fe8c4b1da436986d708ae1892864c6d72199)) (q (ReplayFast.packedGroup 6 0x8be385870f22f245d41179181231946461f18c24a31b386c81e87150da61c4438783e3184a0e3c15883770e062ecc8c1c3a51941460636987110e1e095c1c88c25073e1c0c6505175845e45dc3dc82e522fa095c81e870f072230941f18e7922ea39a23dcd1770f1f460c70d4369a1d23862163c6f10b561cb2117d1772302386c3b291810f1e386c12b8e0300960b948be8e69058e08bc72b90e30f8220c43cd87b906d21f943fb888901a603746f3814f025a04c40f686f10e5908be172917d1cd2095c1c8822f1cf245d61748dc1080243bc719422f8e2a1b4c36b82b11c920ddc3138b9f045e313a3c7d181231a1e3c1c0917504ae0e1c701518b9d0e12ac749517d8e1e462a3c7c257070245d4701804b05ca1c3c72b91911c920acc10c82b11b320b8473c917b02b239a405d82e900a237043b681c710f2379c3c780d5072e45f28c8c7650e2a1b4c1138377070245d438880dd1bce0dc41cf918f8e06304a8bac70b0e1e45d41fc518da302386c1c090c4a3170b848c4c01d0ec9461e10882e086d346041b4518581ba06b28c0d18107ba0f843858c5f230a384c38a86d30dae1c2c1bb8c150c4e08bc6b4518587b60e3c158918387f638628c0c3dd04ae0f6c1f087b98e160e4462f436987760ef41b4836506c60b1c3dc917705ca386c6cc82571c0645fc6e080c5225e071c0e18de71c66052c12b8e03018a44bc0e18e3303be071c6f3804b025a1e4c3cc887710ae1e343df917d21c600cc72b82b31c9145fe17682e91c920adc73c47b98e1a1c3c8bb8e1b04ae380c8bf8e33035a43bc06e8dc11bce02c40a687b8a2ff095c70180b902a61ee68bd804900a21dac3b6887710f21ee43c790e31cae45f46e082ed05d239241588e78a2fb1c3438781c71bce03e40d781a8838f1c3438781c6a2f71c343878027005237046f381c781ba071c0d55179a2ea0fd28bbcb5f22eb0ce41958754a2e30d941f283baa1f3031c87c487d90fe21f485a51658f1e21e43b64a6986761c2c8b290c3001245c45348a630cf6441c53251739c2e197c70f5171a1da0a441558e62a2df032c0ba8066a06740cc6c645b7832216dc712516d8e161c4425c915aa2d70aac75551698e1e0fd28b3c00500a9459619d90c30ea9457601b915ca28712a48a14e43853e390a8b1c0c5225d458606e8764a2bf457c8b08da9036236ba8b0c1b7036637528afcdd91c2206d46d8515d8e161c4403380a922b71b1435151599c6a077c702510da21a37dc0ee8df8a2af38bc0ee81df1c2e095c6ff514785a2066605281990f8936ce8a38db31b7145560628066a2a712ac25387ff1d2d454638690671cd9431e10b90c6a29f0cc438782e30422431a8a6c8690f79452e6ff8ddf1b2a45260a6812ca28f0bbc1748e448edf21a43b748f9809a0a4c47c51458e1a12ac8a1d0671cb1450602580a5220a04d289ac0c30149446e43f87da9b9b1c4436b86bf0c7a0d0c6b8862f1b9a43bc713510d83be079470850e58f8a44341a54db385ce36ca86cc70b18be316c33f8c548eab1d5487248f9805201423aac70f0e1643243aa4757a1b20d2a3aac00921da1d543ab911b050e44d2452c38121c51d5612b88f921da00243aa8e150c5e389a3aac0090eae197c47c90ed0eaa229488b8e608eab00243ab825721fa446c1758754a27f445c7504b0da22e372a3aac217009a197c18c82870e1e1c2c16887c50eaa1eec58648a58e221c34385856b1a7619fc35f8d388eaf095c87e88f90012446c18c828721da1c3c386870b1ca6385c0269067222e44fc7368e73095607a42b580a50f061e143aa87570ffa1ef48a088a504c9450638690671cda12ac388870b002611c433c86810d8634f2699c03f011923e612b800922360c6414390ed0e1a419c88b88f91a66394c7398e171cda12b4037913f009a445c739870f0e1607a405287850eae0fcc3de838104d544fe0618e6e9a671c3c19882df05c608d415d48f9a22e095c004911b06320a1c87688f9226a197c89e8e151a66398289ec06d009a085c892913b85a21eec89bc8790f8934ce00490ed050e446c89a865f0e1a1b5c2b5863d1a6544d603691170e1a419c12b8e1f1cb23a6c0f48217095a44d486348f9868623e2881d1030f7923e688b825706320a1c89b84ab0cbe1a1c42987570f7a23e47309139809a449247cc2870e221afc38688f91a7244942b58e14a26f01b488b870d20ce095c18c8e1f1cb23a6c0269125095a07a43de87570f0a029489ac0c31d2d44ce72c8d9b224a02ec83051318f0221dc3bb512f806a0232896c70f0e16327433d8c98a2571c543898035006e0762894c67b16fd1d8605287610f15449e3c280a4a24b085c133511ba1da002488d90e504ae449470c8e67222e3a0472a91270e1a1b5c8338e7b0c7a197c2b58d32a24f18bc74151258e1e0cc416f82fb0575448e00e82e2a2430cc4171511fa1de38c288dc70f0e160fcc8768009223639f288ed0671cf5446e72a8b7102a2399c10b8323050e01341c082650f7a1d5c3c28dbd00d202dc25380a50726095c70c81e922333a0488bc4b50e1a1c2c88ac5250bb5444e0ac90d6a223019c01b8dde8ea3012c05d82a902b202943c087850ea21d5c3b58797221f0144001812ca21b21e43e8510ba20a02923eac7d5014944264348796a20f1c4435f51058f2e) (q (ReplayFast.packedGroup 6 0x39a28ffd0fd1c2e085c1be51fd876e31ea8fdd1fb06460c9472b51fb9cca0c8474951f9a0ce3a6a8fbc3ff1c5d47d605291f38f0221dc3b58054a3df197c8f751f18cbe31f21bec37d04cd47be168867508dd47b625180a4a397472c052486190f6218436851eb82b246823bec0770efa1f028f4c3e115094736386870b0e1e47341ee83e31905479e024828d00560142865d0cb00b147960a980b905260c542894e519cee469c72851e38092014a8f0c31d062639e28efc63b0d4d477632f8e9aa3b7009c0148db7038e37728ecc049005a014a8a1c70d2285475e1928e76a3ab0e1474351d3870a39a28e8c3fd1bf1473e2f184c28a27012488788310f82099400780050a25443e02487730f36443a52fc4ad14bd440e881826aa39b1c34385870f18920f8461051cb8f0e472642b87eaa38f0a6c74851c5895202928e1ce79071238028e0c70b0e1e0cac1fc47cb90621f2a04ec70f1c8e027473351bf865a1a9a8ded1bd1c51469e10d91a6a37b0edc73b51bb84360c2a8dcc70f05ee0b7a8dbd131014946d610d8254a3671e0c052503b814a40ec25e51b1814a130c81dd03b0f0146be19686bca2cb459407c51ad9cce0edc73c51ab81920d6a8d4c4270a41469e38782f305c1469636b870b22e9468e02480b100ee014c3b7877aa3430364096519f876e0b3a8cec06d059d466e34891938e221af20b1c16302b6374a8c0c32906b5457638a870f061e0c34880c32705c543fe387918e9c2322043eec87b0fb9375611782570f721c2c3878b738f220e42117c22f2336386487f8b731c2244048cd8e192302375411782870e2a1c4c388803700ce455405381d722ba388471486c30d6a27340fb8a4e96e744048c08dd5045e0a1c8c98d8d006e2dca880d19b1c3246046ea822f220205e487f5101a336440470c519ba30237543dc822f050e466c01b80cd00ce05c48748390a337464c6c6477f90161fbc3bf51998e1e439a8c9d1931c4d1df6418877ca32f0324180835aa3270abc1175181845e0e848c04d3381920c04699518181d21c543698379230208bc8c983af182546562b0854f0ba9464e3868bed0e16305436987110e0a15442b18be10baa16cc712518181d21c54369919306f246023b0c7611015464e1d0822ea3231c5438981d9225645528c7c21f065e0b8a8c6d18d01da03c4514518d932e03d44885181845e1b4c388895d0766463a8bcc32904f944ee05287a58f4a014a862c017006a076c0d547b98fb61ee23b3c7671025373619490d296bf2204410c87b10411ee63dc822e94bb44243e347b98e1e1c2c1f986d30e1a1c441d7839b075a317462f8c4512e61c142a88563187a17542d98e8e845f1c54369870d0e1e08bc3dc81ad01ba2974548839706f229f252eca5d02520e44387870b227629723dcc70b045e2c0c3878a9f07c21ee470d90e907e60fd470c838106220cc419a83391c2e38540048b5f05d23732437c87110dd388e3c480a494bb08bc52e8a7d0e2a1b4c1bc80e90f721c3c54f870b16060f846ba90e923020fcc1fa916102de0e2c1c080a706220cc470c8e150412385c5af81cb05d236ba6bace1b04ae380a52ec36b0f721c3c1178a9f0e162c0c3868a5d1bee43bc0d6801d002e03746e983711bf609541f0905f1c0529761178a5d074624a252ec2570f7208bc38986d30e221b640bb816f0e0a388c2808b01157e0e642968a9102762b3a3dcc70f045e2a7c3858b0307c21c3c1178a9f0e2a1c4c369870d0f72384412b91610eca06a46fc8dd9002e076c52e8d7506f2220453e887b06c61f741dd4a5d925245540a68d8e8f731ee41178a5d125245e43878a9f0e2a1b4c6ba90c5110221ec3ee8821231a03a41bc87d114f94636386822f15b61c2c581918102762b3c26685b30add29768bc87b9045e05240af81672302095c6ea8d8d006e297403351819bee45846e9481d903a20ec443480f90f6203a8bcc7b90e1e1c2c1f9913b82521e426bac70d15b61c2c58187130e2235d458090b50b4a16a42d98ae7159e152c2fd4d758e162c0c36987110e0a15442b18acf058e2b9a3dcc7b91c651f461b183ba8f73386c12b870f045e2a7c3858b030f7245c41c88a908f731c2c5818e030e1a2b6c36987110fca1fdc4448155072224a454886f3073e16cc5808acf0aa21c12117c22f06da45dc3dc8d750fa240f671984011cf11f466ba82571cf21c3438781ad035243bc00e80dd035e37046f38069016a00bc03b877910f21f4481e82e306220ccc1a58e930d6a3a2a81ec7150da60c2c1c8837916420e5c58b4d7584ae0e443edc70f0fb6464481e4b5f809a385c87e82172276438a3dcc7b906db08bc8bb8b5f0da61b5c385836d1c3645e41aa87db07c235fc1c782b104ea389c3138d750c7e35a28bcc36d1c362d7c38583e117111f6e1ee870b07c2317a1b6c25707222d7c385836d06aa2e2459083e122f2380a1b6c39116be1c2c1b683e107ba317a1b6c39116be1b4c3888e0322f22c841b682450e063a446278c5d0c96316a1b6c70d188a1c54369871106ee39245cf837106da0e941d183bb18ba25cc3ed87050aba21fc2948c39101a424a8bcc7150da61c441c38397073e395c1588377231d2d7e38a86d30e1e40f4596834d16be463412b8391184a0f8c7018387072e395c5d982b106ed45d631e84b70d45) (ReplayFast.packedGroup 6 0x1e5c3c088770f9e0f6c386870b0e1e494405585db0a12445c28c83951cfe0a4c92182e105ca0d2c3ed86790cf647aa921c78510d21ef43c088770ed60124108821b04ca0e249218dfa9cff01248e18e7f1c02056c09952518e2a1c4c386870b0e221c3c16f82e304360c3c25a85db0bae02b428c80c70c0149360c683270ea71c4c386870b0e2212d42ed87530bad492e192806b03ce1c343858e53222e12d49258dfea48f063492383db1cee3a7c87f924d08ce493e88b83950fb5493673b90ff1cca0f6c8fd81e700d61c343859117096a383c925c5db01b20e2428491409ca31e1443487bd0f0221dc3b58e7721fe39941ed91fb00921c3c7288327051a084c8f382e304ca052400e8381071204fc70752478972491c924c33723bd491e386870b0972176c0f38a9f2372445c28c8b031ca639c47338dff02b60a4c910c3890a2546e618b83211ca9393e386870b0972176c28481e700d6445c5818e5308c637fa581c70b0e220ccc8ad4a9f8e1a1c2c25c87eb8bb6175c3898711065a1d4e28c86010b6f033c056446381b20e248a0418d8e1a419c3f5818d017a3a82175c3272371063617587eb1d5a3a6c255818d1d1e0bc4739865f08c643b4730446385d61fac1788e7300d6062c385870f21d23a043aa82931606431c2db8a9e85e31c2c38790c8831b0bac3f58ead095601ac02481e7064a02943c188790f421f143fe818d21fe4884739418d85d61fac75684ab00d6079c0248325014a1e0c43c87c51cc20634739865f076e085c16a418d8fd639841758ead095601ac0f38049064a02940c68e8105260bc43598eaa85e30c94387875705ca0b8410d82f11c9d06363c188790ea61e0443b87770fd601ac024870f064e46e416f82e31b960b941088027247a01dc231818d002949161fd8e84a48700ac02a5241817602f474590e91cf948fe20580c9093d3a4e0048e928fd71c3483387eaa47b009c03d523b8c5e3a728f5c0a50f1220c442c86af0d1532961fd8e7a8fd70bac2b58a5f03d201ac0248e97017a47ac18880a50f0e215c3f5923b1cda329474383350656396473d92398526431a652c56b1d2e3a7c38587110e1e0edc39392390652329291cc56b24723a7a91dca5f00d607a474b80bd00920c4405287891062216474f833121fe0c9c7438e591cf61c9c35a82930d1219a43ab4ca58d8639ec35a8ca4a4533a5c389870b0e221c3c2fe8e350bc63232913c0490e1e43fc1718e5904360c8c91351eb8ad63a5c05e82eb1d3e297c0f4806b00921c2c38792291cda0c7c052878510d21e5c3de923b24320fe41c0923d1cb20e2c8f5921ea47b012414b90e2a47715ac74f8e970e220edc39386bd0e161c3c65286b11d3948e61db81e9063e1c9c1f3856b245f0e0c72c522985d615ac74f8a5f03d201ac024870b0e1e43fc1718e59003a084410d83231c960294146802b0f021e1443b88690ed61ef4028826502920e0409f83f9243e0e2474342eb8e1a419c9148e9b00d601243858ea1017a128c91780ab06220cb419b833906663a047308e8f1ce60a4c10b81e706fa18b434e86a905d61d5a917d2291d421c2c38784b7245e39cc91d81e7247148ee38586a70c5a48a474d84a3017a01ac02491df1cc23aac18d821724630a6c1be522f8e161a8c388870f05be02b41ab86c4a3e7012438790ff05c6398410d832123e6393a916c0bb016236f2914d22f067248649178337065a0c44055856b03d248b4035870d2452419c9185233814a1e0443b8803097d48c6024870b1d2e39ec72c80bd094a085c14980a506fa1e043c1862d10ee21e434e87cf0f8a1aa41a5866905a948be389870d0e161c4425b86a3245e11f49188480a45f1c2c9179232a463102c91880aca46f0ffc71a522f8e261c34385871124520c7491784b308fa120405686a3081648c6918849ea45f15ac0f4806b00921c2c74b80bd094a02943c288690f7a12dc353862d23be396474e829b224948a62b581e900d648a49179150a4533a5c2529228a45b0644916923b067248dc747523b8e161c3c91b923987ea3a3a919c56b0e1e0fd4743522da45a48cc19c9218a46748e438684b308fa1c4c240840b2466127a91cd22d0ad61c2c38790bd1d0d48de035870f076e39cc87f8333245e0b8c7308e9b0422086c1908e4f051a3a84024870b017a128c1be92358c5a12dc35352338e161c4435180ad24630324362522d8ad60644035870f076e485c87f833305c6084410d922d245f1c3c19982e300421c342598480a45b01243858e971cb2392c25b80bd094a0c8414686a70c5a0df2914c0490e1e39b474b90ff066602f4914522b86660b8a914c2e31cb2086c19092279c9647ce052828d005647ca912c7270cb234ea911ce031c0a004490551dd8e4e47723c5c78b014948861db92098cbe0044904521f9c1a15ac702521d9d5a15ac86e521ba4360c7418f91df1d25486e87f8e6923be475a90ad1d7242948663868e8f20ce15ac7435217a2a215ac73952159cd20c7c74952138e4e0f9a907d20f09354846020808c80a70534029520f88161202906cdd522e638a2905c65f08e128c6386870b0e4e15ac51851d7863a475a904c2d30cea11b28efc70b23bd004618e83b70022004c0cd846905a9481e1fe8e30a40b03641c2812ca4071e04052405980920162900d1e1062e)))) (q (q (ReplayFast.packedGroup 6 0x63403580490e1a1c2c38780ab096e47ec052878110ee1ddc3b587b51d423974752872719060edc7379259234e0b8c16f80271c9a006400e821105ca0a348f3823100ee05241b580ed035e04746f64007800e3aa4728800700d60124386870b096a176c3f5850923f649a28f9c8790ff939460038e511d53128425384a30fd64372728c1e7000e063403580490e261c3438587111ca2176c2eb85090fd647ec05287830f0a21e443487a10f8a1ff43cb8ea91cbe419c88b851908c6488c3008e6b2495471e19380ac9ca312d4003c18d00d6012438680071d2a39447478e5703d2419c74391fd23f63a4c05287810f0621dc43c876b0ffa471c8f951fd8e160cb435186a71a6e18b4734831b24493a5638684a5094647e2728c1e7000e063403580490e1a1c2c387926d23f602943c38857105a39447308e650e4e320c2dd83b70bc6394c7168e6b864e16da728c06b03ce0124052878310f21e843c088770ed6079c0c6806b0092490472883b70336000c8fe4e518e1a419c3c38857105a1e0c43c87fd03ce0634035870b1ca23a5439385bb0bbe39ac19392271a6e11ac25d8d3c9cd74544738846b08ae1214735526d83ce063403580490e1a1c2c387832d0d461a9c354862d1a6e49b47308e53063a0edc0528c830f02113c43b8c75100616ac261526d83ce01ac1909225852e47be02480a50f0221dc3b58055000a0df269bc70f05be004e1ab80ac800f063403580490e1a02ac2508d371d1e07a483384b71d0e47ec74980a50f021e0c43b88790eee1f143fe91f3000e004c91291ef1cd1489638782eb05be3704172848900f547ce905846b1cd212241758dc0a38f012400391c700a934de250818d00d6012438681e7096e47ec05290671a6e47ca74ace9b1ce611ac17584891b9500463c188790f8a1e840f3806b21ba39440088e94a3e71c343858e611cb248947324d378e1a419c3c188790ffa0634385871124823a548f987271a76113469b86790d7a34f28f9c1e7094202ac0c6806b23e53a563c188790ffa1e840f384a10152063403590dd1ca211ac1db8483090a12240cb8e951b9e06bc935c041011d47ce8f98e9b241639ca930c7270b7d49063c088770ed6012400391fd852e0152863c7110e2617f40c6870d0e1e3ab47208e510bc647f274ccdc105d639a20c8c38f0289063674c92410e161c3c0c68b3124c106360c8818d0b4a49ac936926f00d61c3472e8e7d24ae0a4c83381e51d2e12ac863914f1cdd49be874926da4d619dc74c870d24da419c8c5526b9d323a4c8619260a4cb430c74952619d323a2c0c8d2611d3206449248e93094e49948768e79063249aa932c191065243a474c92610322492474984a7243649aa0c8c70d031a1c2c93085d70bba176c2848e990e221c3c9328e93094e49b487486c324ba1d5488b926f0d6a49c40f281911bfa0a4c55052718d6a129c0358049236149be035818b1caa43ec70080d9070e4502936d1fb24d70634386870b24c2176c2848e9900d60124934d1170a32380c74680d903ca056c933c0a5220a04ba932d261031a1c2c38887eb24ca0c448ad5265831a3a6493087eb0e1a430c932906709463a1a932c18d0e1a1c2c93085db1d3201ac0248e571cf20a4c88b85191c063a340f2815b21951fae386870b0fd549363858711249944360c5870b0e1e07748868e3307160fe2931c5470c0144b6386848099471aa4385870f194619fc8965261896a0632896c70f225a326a92ec3190646395274cc18d1d3202bc05d80b1017a39f492c83b7096a496c3ff925ca4bf0e2432f8c24a4bb0f6c2d2870f1d2e44fc92b8e5d072a0e2454f8c250cbe3a9292dc329015949666e382eb1cdd493e73b82eb1b9d48263d087c50ffa482274cc70d20ce3a628f5c70b0e22129c92690dca0931c34240840b08fa0ca405680c920853a668f583b703ce063403580490e1a1c2c82484a10bb6142492791170a32381474c80d902b604bc3cc88570f9249649248e9f094e3a5a92cce05063a0f6c385870f1cb20e5410b838905aa30ac289868505263a7c54f8e7aa49f063482484a10956128c233924f24923a92927c3db249d48c6385871122b541268f5831d03ce063403580490e1a1c2c05287830f0a21e443487a10f8a1ff43cb90492412445c25a8e050bb603642848519025e056c74c5049a3d60c7403581e7009202943c288690f2e0634386870b096a176c2848ea92462397c8248463222e3812918c33724b245b2754c70d0e1612d42ed8509009248c428c80d9025e056c75452598652477a824c70d031a1c2c25a85d70bba176c28491eb063a01ac0f38049014a1e1443487970f0621e43e2878110ee200c1db85a51cbe085c16a846508c648c454f92550d3a1aa48249257a27e382292ac0490c5a0df4149925385363a0a918d1171c1d118e0f3806b08c53a8e024870b0d4e18b49188ea2a4a300fc0495209876e0c740f3806b2411493619b915aa48f1774261524389723a928f5c7ff248e47ac25384ab1d2d47ae923832503ce063403580490e1a1c2c052878510d21e5c8f590ff222e12d46ff85db01b2142428c812f02b639c28f5d247031a492c926818d03ce0c940358049014a1e14434879723d6397e024870d0e16445c25a8dfd0bb603642848519025e056c72f51eb864a0124052878510d2) (ReplayFast.packedGroup 6 0x1c348fc42f18022003c3868ea50956065e8338e968023001c0c685bb032e440c00490ed0eaa004417882a90092013c386870b0e1e2a645708adb0d020b2432f867b20ce44ca178c197001e0bc47374197801e3a2c5188197001e001c0c683b70e161c3c3868c8318fa1c443618ea91d4928c62dd8a3121fe0fec7344d398152023263fc2e105ca1d5a518c00f031a3a2c3fec38f239916ee00780071cf9003e0038711001e128425384a321ba47ac86186c5094e128c86e8e9509420634386870b0e1e1a8c199915120ce445c7438e59072a3814237c3b70712308204ec70d2239003e003818d0e1a1c4488186c3001e00243aa8ea3000e440c00790ed00121d54008806b0316012472a809d014a07a488c90fa813b0124385870f0f0a21a43de846f1cce0cc417183f9013a08441c0828d04c911be38690671cf6063432f925315b5003e003871122061b0c0c6806b00921c34385870f0b7628c423790ff242a34ec0f380a50f0a21a43cb800f0d6a1ff463f8e5f076e39c42ed400fa20611bc87f921500d601240c680070e221b0c2dd8d3b03ce02943c188790f8a1e843c088770ed6062c007446f94621c34385846f220647ec2dd80070e221b0c0c6806b00921c3c69c8e931cae34ec35a9169052618b43ab837d05ca461a69cd1030b76001c38886c3031a1c34385870f1a721ad469e83e118fd34e688191fb00d60124052878110ee1dac2dd8e65052601540028e4c946316ec003871122061b0c0c68d3921fe485469d81e7146134ee3868e931cd21ad483390c6946301ac02480a50f0621e43e287a10f0221dc3b590ff000e1c4488186c3031a062c25a8e5f1462003e73b91bd001d34e625a87eb0e1a063488180070e221b0c2dd906723f602ac03580490e1e34ec7498e571d0e1ad41498d390eae197c17282df1cd134ee0c69103000e1c4436184b501561c3c69d82e30422393473287fd1cc139360358049014a1e1443487bd031a0a4c1328381239934ee0358049014a1e0c43c87c50f421e0443b876b000e1c4488186c3031a062c72f87fd1cee46f488647fd8e1a1c2c35a87271a7916ee003871122061b0c0c6806b00921c343858e791d0a41240f39067064a43fc73d80a51caa1e144348797222a1ff474087271a7616ea3fec70d0e16176c29285090a3239fa2ddc1e700d6012419280a50f1220c442c878710ae20b43c188790ffa440c0c692610e4e14242dd868b097639342355115800e43fc72a82c5064a079c0c6806b00921c34385870f015612d4171809d1d020844146872706fa34ee69d86791a79440e8618197800e065c25b924c832f1c3438584b7032e11be0f381e50fd644547014197a35a12dc003818d00d60124386870b2206395c8338b0305260c547438e69014a085c3c1925510f21a9c34e87a10ffa029c354875705ca0ba41738dc11c9200fc048808d090606bc23782c9032d440e8d6806b00920c5c05287810f0621dc43c876b0f421f1488183b72219440e00391ad062e12dc5819102a35b001c035870b0e2239e40f384b7160649247338e552372085c92a91998d8a1a728b4c6b51a69443600387110d8a003a881c06b009202943c288690f7a1e0c43c87a10f0221dc3b5818d1ca639a41498055000600140cd83dd04c9431e743865f1a71003e0c6806b00921c34387819b18fe000c007805506820b3a824c70d0e161c3c8d68e8518fa320c754c67b18fd34d6386870b1a7a34e43408d349d471ad41548adc802347ec92e8008800f001c87f83290022128475491df14be3a8c74984ab20913a8e52f8ea2a0931c343858ea11d2e41242eb4ea98942129c251924921b9004600383290e161c3c1fa8011000e0ca487f818d218e477c7458ea91cde394475250c7896a12dc73784871d16397c728c70d0e161c3c1db87271905121e25b8ea48023001c1948011090e079c2db910c890f394400880070652121c9248ea90ea63a3a754c32921fe3a8e0c687531cbd39c628480490a4a14646ff8e7101b2056c0974e5f8e1a1c3c7398ead20ce0edc8f88e9a890f01ac0248011000e0ca490d80a50f0621e43fe90ff031a1c347518e5f090d3a8e0089249000d397e0088007065216dc3c38857105a169400390ff031a1c34385870f218e1c9c64185bb076e178c7174011800e0ca4385870f07ea0042728c0070e160ca48b44c758e1a1c2c3878c8318f616ac63a4011802212d43f54011800e43fc25b9215031a01ac024870d014a1e0c43c87fd0022121e7348e9320ce3a1c32f848708dd004600390ff096e48540358049014a0634386870b0e221c3c0088a311ca20edc63e8c830cf61af463f4e51896a39ca518d0ff0e1a1c2c3878727190634ec1db865922a11fae0f381e91d1d001e3859199000d1ed688180a484630c6c8714007800e3a2c003818d04621ed438690671d4212a474b423183ce01ac0248231096a1fac8fd80a50f0a21a43cb8e5f0462001c25a87eb23f61c3438585db0a12169423192568f6b445c1ca91cc8463079c035800704621ed40c6870d0e161c3c8338ea514620edc63e91dd190528c6386906703ce01ac7508a3122a20c9c9134a31946202b41938e6e9463062c38a87130192033c92c8e3703ae06cc5184e4d8dae101431e84548f6b1c2c19686a31a6e39747378321042e3a8a118c1e7000e)) (q (ReplayFast.packedGroup 6 0x1e1443487bd0f0221dc3e7877705ca001c6ea8293069619e48e6837d04d611940028213071201ec6fd82fb1b59320e0248e011bc6397c72a4b258e1a1c3c0d680dd01a6095c6418b2498ff001c71484871c32387c70a806f095631fc69dc1eb031a445c6fb4c7f852602ec0038dd500921c3c05287810f0a21dc434876b0f9e1ef469d8df707121ed41328679042231fa69dc2930176001c3878d3b003a0b84172834b0d6a388269dc007009234ec8f380511c260094016821b0046102470e4d3b8092052409f838122ce0992581ce951c1d24ee73d8e670cbe3a12007c197096e493425b8197000e1c34385870f1606095c4f781ad035e03749188333001e026c0f581e1031a38046e98dff1bf2176c28c802921de382c6d6816305d2468a007c197096e2c0c12b8ae10e1a1c3c0d680dd24620ccc06991b900921c2c00785db0a1224ec7298dfd1bba3964036814d025e1e6442b87871a76029249dc4b70e16065c3889199096e1c34385800f0bb614240cb8b0304ae2b8438781ad01ba48c419980d323720124316893b0526431c892806d042e1f0492a88310f3634ec7028389026934ee1ca80071baa119c8e6493b832e470c7008de31d06053414d8512801f065c25b8b0304ae2b84386870f035a03749188333237201240078e551ca6476c6fe8ddd1cc201b40a69143014a398c3c082ad1275003e0cb84b71606095c570870d0e1e06b406e92310666034c00f91b9001e0a4c8638ea91c1a381469d8de89d531c2c34e87110d89383610b806d009218b492a912509521f047068df110620e240a6910e801f065c73d91c31c02003c03791411d52142422a50c79bbe34ec6ff4ea99cce003c10b92549607001c70f8007160639fe70b865d1ba9393672c8e051bd20a4c69dc389029a144a570c0b90176447c9164a5f8e1a1c3c0d680dd04ae399c6ef8dff14be394a56dc287070209f254cd1e12402399a029c02900a5297e0a688f8832f001c6ea80490e1a1c3c57081971c3635d474981ad22f6007c06e8de7029a297c036831f0cbe3a1c24084a1096234ec74781ed2275297e0cb8a99064e39a20cbcae10e261c340cb8a5f21fe0ca456d848708fa120491f925a94bf1c348338ae123f6065c0038dd500921c34385870f1c9a095c0d68adb072a034c06e832714be176c2848b251cfe197c72c8e051bd2085c1c4814d02621e6442b87bf247609b273fc2571cda37fc0f58c82964b01247078e771cca07ac1c490490f32215c3df90e305363aba52fc3270e1a1c3c0d680dd01a6095c0038dd500921c2c0c68a5f190645442dd8e591c0a37a410b872707120534615812d05921e645928857069e1efc631867904d9320e386870f035a03740698257000e3754024806f0956197c7298ddf1bfe05341c4812d0f32215c3c380a5017202c471790ef1b71297e003818d0e1a1c3c0d680dd01a6095c0248e771d5a41240368a5f0f32215c3c38c83014939360038dd500921c2c3878e291c2a387c243806f0956469c175832705be34dc3a98e131b5e02b40c68e2504260a3405883530e4e0df433c8b06990702e40588c8295b71c54389870d0e1e3932243c0072419065e0038dd50e1a39fc56d90ff090e065c7374adb800e39fc754818d01562b84386870f23f6388412b81ad003a034c06e82e320ce34ec56d4ea98156001c6ea870d0e1e490c2588e211d2e06b432f801d05c639ba73fc0ab15c2001c386870f096a063486390ff23ae3aa412b81ad003a113473f50c7800e12d40c68ae123f602f4055870d0e1e3aa412b81ad003a034c06e82e320ce2b6e25080071baa012456d806d014a1e1443487972092197c72c8e051cbe37a2824c0491c1e37d472f8e6495b712840558049009e2b6c7298dff00de0e24052910522953aa605e84a10156001c6ea80490e1a1c3c714906722e6387c8d382eb05be01bc7098daf05ca02940158489226201ea751c1eb1c1e381474ac65f1bfd397e1c49148990739048778dce95c3001c38a87130e1a1c3c1968c83065a001c38a87130e1a1c3c25b8e5f096e0cb49248ae10ea63a52570c70b065a12dc35186a70c5a2b8469d800700921d4c69b818d239a0e5412b8e151c4e0c8414d91fe9cff0e441424e718642394a570c32d000e1c54389870d0e1e2b84641ce1b13de06b406e84b719052b8619680070e2a1c4c386870f096e2b8472fce211c9b27bc0d680dd1907320c0564ae1896e49243868d3b096e419c385832d0d461a9c3168ae1063a01b40038049153e063474a80a50f0221dc4018e4d244a3962726c6a91a76001c6ea8465097d34ee00380b9016202f471b8dc721de3882570c0070e2a1c4c386870f15c243fc70b89ef035a037425b925b1907032406781da9533001c386870f1c362a647344ae195c20cb4003870b096e1a9c351862d1a6e45447378e5300de128c1908753031a4892570c0b1017a496256dc0070e1a1c3c70f8e6d1533448c0d6418d83d607bc70682571c49001e00380bb017a39f4874818d000e02ec05880bd15321c343878e7d1d163a9492c83b718fa065e32f81969533001c05e80bb015e39f4518c32d05e312dc05640118ac217da003c2f12186001a007ce7b09523a02003c2f114620044250800f000e0634386870f1d1649341db8e5d20ce3a5c2549257227e0e241ca8c208b77) (q (ReplayFast.packedGroup 6 0x65e00381971b35003e039870f064e0b8c3a9801d05d61c54389838f027e05c40ba81d922be003c3cc4197800e36942558d93009a065a45cc70d188631542328c2e8f331c2c3878a0f07c22812237c073096e0c9c3858d370d45072e389849b0e1a1c2c387921f1c1236b42448c6719620f946164197800e364c6ce8d911b0a0c840188489016e01ee8db807a80e701cc0cb8d3b1c35065e0f381e50fd6064688b8e0280e701e487e8191072a065c90681cb00e63a1c72b8e931c06197c1c380d9042e0134386870b188a486425a85db0a1204d43cc88570f7e09b43178e9080e70e5403c870d0e161c3c1db80731cb2381474f804d042e03641c48c2b184a1c9c3408e9b04da12d42ed87c10a1220c43cd813480e70e5403c83b708de033403987a587061e923acc56b243e0e247304073876e1c34385870f1172308461284670ad62c0c32f846901b2399475684b5042e176c2848463026a1e643cb885710d21d643e487a3002a0b3c0c9802500e60b940d7808d1b9d22961f18a048f4b0e146fe446f800e1c3c6c98d8b24be36920e5c197241a06441ca80790e1a1c2c7348e6d1ca637fc73b8389095611bc25a85db0a12118c386870b096a176c28c85d7000e365438987111cde180405b8db90ea6072c341c459092d072e01a80cd0122023c1a6820303964642237c70d0e1639cc90b87271891065e0cb8e7f1c3d065e19681910e1a1c2c0cb84b70d4e11bc22785da88df0cb43aa8395000e1c343878d931b163664819846e832f0cb400387791b2906463898711032e1a0c90688a5019a445c52f8175032214743d24a5f832e1a0c906911700f2297c74392191d26197c7478e330e261c3438885fd1d16178c6934a5fa22e483487e83b7154a2b6c52f85ba95b70edc88b81290e1a1c3c255865f119231f42b592091c7a21e43c180a50182495a552d117243a23e675687130e2217f447c8ea494bf1c9c91448f98e1a1c3c1db8e5118f6178c72048a5800e1c343878d991b3636941db865f18fa445c8194683865a1a0c3ffc0cf05e11f3e0ba8547041d06460ba81908f4b17dc1074683865a001c3418d8d0ef303341784683865a065c03c90fd0e1612dc35391170c5a1a0c7308e9b1c7a3a84755804d042e128c14c80c106f91a0e88b832d000e1a0c3aa90328d071c4438991170bfa0cb40038683076e36643aac0cd01591a0e19680070e1a1c3c63d8c75015a14740668d9f0bbe367233ece97018238d2243ce8b018238ca1b4c0071b1e03046ce4197a22e385c7368e6902c739cc04ec56b0ff901e603c831d0636395a03cce711cd1003e1c091cd245e15ac1c18e608013469434f40078e161c3c0078b310e1a419c007870d0e1e058c0d6801d22421c343878163035a005c00e825700f2003c0038dd5032e00243aa893b06d243bc5b88a691b6609541b5809d0cbe0ba46e1409d8e1a1c3c0d680d313de06bc8b0825700f2027404a8ddf14be37fc014814d22c90da604e80071baa455c32f915882c7003c385870f2192003c385870f217a121a04ec7ff001e1c2c3878b31001e02740b1825715c20e4c8e041638176003c0038368813b003c385870f013a0c441fc816304ae0e4a0b1c00f000e385418a8368813b003c386870f013a06b400e912102c601e400780071baa0124027870b0e1e065c0048755127612ac8a286830cfa1a148a88293154a0b2489941978e1e43040074163801e058c198819700da01bc7364197800e375403c800f013a058c19883391276002402480a50f0221dc3b58a5f0cbe48e472c41638e1e2d54007409d80f2003c1ed80071c32387c70a809d0956499204ec293000e387c037800f00921c2c38780a5229e1e142438e1710d20ce43de88a507f101e6874800f8e1a003c03c90671d0d01e6003800f1aea386c386870f035a03746f3814d01a600740cb8ae122f6375403780791cae43fc7348a990cbe3a4c19b8163013a07b4747818d8972493204ec049013a02920b1c4a12491027602487810f0a21dc434876b0f2e014456d812c80f301bc003800f1aea386c386870f035a03746f3814d13de06bc0cb8ae122f639e447c876d10f21de404e81df1c663a2c8778dc1091201e204ec197001e39e40038d751c361c3438781ad01ba379c0a68ae111f21dac43b87930f020c5403780d300921c2c052812f094212a428485db1d1d003e3869067001d014e35a84be801f001c6ea800f013a43fc24382571d46003c04e90ff090e1c3438781ad01ba065c570825723ae01240298e051bd239b4014814d00da058c05284a123d63a5a0b1c0490f49014e007809d21fe121c386870f035a03740cb8ae104ae475c024806f00a625f40524053800e375487f8b0300921e0443b876b02c6197c0298dde82c71e0443b876b0092014c6fa409d801e065c00387130e1a1c2c388870f23f631fc12b89ef035a037404e81eb03c206347008e0f1c0a37e425a85db0bae43bc28c82030d86382424d8dad1c161ad42448163131102760cb800f23f631fc386870f035a037457082570f9e393404e47cf801e47ec0cb8c7f04ae0e5459287cf12fb12ac4be47cfa2fa0b94037870d0e1e06b406e80d313de06bc5708257009202943c0878510ee21a43bb876b0f2e412464187cf23b637f46ee8077029a36dc02882fb1c851f3e0378049014a) (ReplayFast.packedGroup 6 0x1e4c019837110ee2e3c5cb878d031e03e23c7c00f00ee001c87f8d950eb20ad406783290e2a1e3a3d0c385243d1e3e186835a8eef00842214759856a00e46e6916f07211a0e386870f19020e945d546599d2643fc7348e79000e366438a871105661afc7488e49060e1acc1738b8480ef01dc32c903c80ef196403b87fc839704dc07341938432096203bc0d7001e196438a819321fe297c1db878f03960acc183897d0d06003c87f865914be0edc389870d0e1e126c03b88c31192119445f4077801e43fc32c87110326072c15986d30e060a1c06b8a5f076e079c54c90fd00ee09d40b1c3fb02c501de36b86d30c4e1c4c24d88b900ee197c65141cb801e1964388819321fe035c52f83b70f1e072c389870d0e161ddc0338759096a18042eb47778e261c34385871101522b6a3acc70d0e1646520e5ca5f0eb2072c740407780ee1ddc71880b51b611dde05f80b31b7901de052878110ee1ddc3d08e311c8e36f40d9803105da01da3d0cdb30ead1e3e389870d0e1e00dc01a912b0076457c24e8a151436119450846598cb2003c06b80070f1e366232cc659000e366c00780d70f1d196606b800f21fe43f43c786588c4b1894720478f8e221af406682b50f070ca41af465983ce43fc90a80070e1e36946ca84ab0cbe0edc464920910f21e0c1b480a488df11bc71b80b71b6111be06080b31b8d06661fe8e34832b0ff4717419183320b5206bc00f013b12dc924400f813a003c3c7409d801e001c035809d1b323a1c72b8e79009a0c5450380d71d26462c0ca8e8b01861ad40c8846f0f021e1443b886910061e5c3ed814902ea380c1c391a081af395c73c8315009a01ac0ca829101ae06460f2819081af1c3438584b90bae177474580c30946001c6cc80cb08de1e0443b880301ae1f6c3ab84c104060b942448658832b39e472b8e8f0ad60e3c74787eb000e36640658315009a01ac74587c50f061e1443c88690f421e5c3e78e0301b20e1c0ca812d035e052410447cf81961c4c3888175028a083c3e785f6940f0274007903c91f30ccc3534659a25e370206bc6b91d210276035800f000e079c8dc80d7013a19646cd8e591cf63a7c74b804d094e030c35a80a50f021e1443b886910061e5c3ed814902ea381491791a08fb7032c923820e8cb3035c0079245071e19643ed41978e16065c1f08c3488c7315c34090d8859f001c6ca90331ca236820b1c93b0fb5027600787fd001e0fec38887130e1a1c2c04e8e81096a2b6a06bc00f194a1c5400780d706661c3c16f82e304360c3c0b180c7015a12e41fd846282c7003c3fe800f01ae1c54199870f05be0b8c10d830f000e0b3c25c80ad018a058a3fed2371cf5035e00780d719491f1606184a501491e1e3c380a4859f118c16787fc88c7027474042cf8ad6072e1ff8e3c8327001c0b1c8f91b2d035e00780d707f6395206bc00f140e1c3438581cb01ae12e42eb85f10326058c167846288df128c89a4463806a032c23742cf842e0edc02691b900d61b4c388870f05ca0b3c3e3838f0e0a21a41c187bd21c60ebc6144163a372399c73780c302c5064e25c870d0e16176c28485d70bba16948dc87150e261c3c185849b03260edc2318e7d1b8e0ba45968b2908ca2c9a231c4a30f8a36f40618463161a36b23e2c4a3009a079c03580b7091240ea0c9d1b91cce36e473780b502c7128c72740d7809a46e40f38aa502c60edc10b809d1d42128c065806b1d02030c052878310f21e843e282cf05ca44bc87c81af1be2035c0c94aa58e2a1c4c386870f0616126c55283b7164a2b8473e8ea105d215ac5944b25813a372a570c70d0e1e12245938c6705d215ac7404aa58e1a1c2c3878db91ce639bc2b5848918ce32c41f2838f1859072e0078a0723721c4c386870b0e22072c55284b915b7175c93185da954b01340f3806b14be0edc10b8adb0f0621e43e282cf05ca2a9256dcadb1cfa38dc75080bf23892b6e25180a5018603047184aa5806a1a0e062846f8e261a0c04841cb8e221c5400787130e1a1c2c24d81d708de12e42eb85db0c02146c1ca81ca88df1c5418587130e1a1c4438785fd14be0edc237856b142a319c63d8b2900ea07ec6d84a5fa3ee399a503d1b903ce01ac0038d931b3a36546cb804d0186128c1db8217014a1e0c43c87a10f8a0b3c17282e905ce36146c8803f140e43e40638d89011a035c0d78192940f001c47cc3ff1b1d22e638886bd1d4a373c757848920c51e6632f87da8eb315ac72888f88b77158430041cb8e2a1c4c387849b03ae16ec1db81970eb20e2472e8e2d039636da3acc70f1bf238240e58dac8b7739bc7178e531b7237fc24481b30712281a237c70f1b9638f475081cb8366122450841978e1a1c3c6128c2108ca3072039c28f06f9003e00387130e1601cc175832708de003c70d8e1f1b1a38547148daf019a02b43a9844d1c42389424d8e2709121c9c3178cc4801f11bc0398327000e1c440078d991d2603340568753089a486474586bd1d221ac469a400f80d611bc3878073064e0b7c17282eb234e0b14385871103ce1d4c0cb80cd001e02b41ca844d0d7a072c74e8e591d3e3a5c2dd86b10c5e1c9c6bc41cb8e221af4389849b03961e6445c8759071234d472e86b11cc522e638588b921b21a0433c8c628f3339941c4870d1d4a493c90e84891859))))) (q (q (q (ReplayFast.packedGroup 6 0x74205ac3d5060d02ce2a68700814b02948a081350b6a1e6c04e83e6814b16cc2d891cb07cd027641887ec80f30e1c28940778642079c1db90e307ce1ef443487e880e743a400440338fde2002017c03920d1003e43b879e801300240078ca51d0d003e007818b04ae0e443dc8033005e43fc734865f013a3a4a017c00f00ee43bc0198dc113de07046f3802f031635d402580091cf21c3438781ad003a06bc037825707221b5c38587111cae0e1c14880731cd20b8c1998e930d7e18f474886b308c6318a039c315016a438c174877c8067003c12b800900ee43bc0c583910f7201e4019838500e501e61fd8e0080ef002481e800907f6481a019c71309350026007818b001201dc143836d056a00ca03bc009001e095c1c8918922f100ce00490ff000e366c6ca809d0cbe3692004c00f04ae062c00387150da61c343878395001243bc4f781ad038200740528079006601dc6ba8d991cae37046f38e69056e45fc1bc8e4922ba0e1c05940778e1a1c3c0d6801d014a034c4f781c1019e43bc0c587b904ae28c43d28713093601dc0a58e05029e37a2059c3711615029638791008067003c00490ef0316095c1ca871300f200cc6ba8e871cae37041c38e8b093612247488299150d00ce386870f035a034c00b80cf21de062c3dc82570066019c0a487a5146201de16787130936052c7368e9f1c0a3a5c6e1806d03d604b425380b7221501ce1b491cc8067473400387131b26366c6c5838908ca126c0cb4009801e095c167818b000e00cc6ba8d991d0e395c71981df00de01cc14382b71c923a441c3821300ee0b148be83271d320d54059800923f63a4c8c5862f06f901de0378e5700f239a487187c110621e24745848723d901ce38780f9000e36640ca80cd00ce05240378e33031635d40ef8e5704ae0b3c03c8e8b090e128c052878510d21e5c1c38163025900ce007818b04ae0e543dc803305d61c4c24d81990cb24732019c00f04ae0e5403b8073056e0a1c0194073801e095c1ca8077032a035c8fd80cd03161ee4033814900e645f4175832705ca0d7c354818d033101ce0078257072a01dc06b91fb03161ee423487110d7a01ca0e3c0dd0045065601b819480e7033412b871506c20c340e3803522aa0524039446980ee033438886bd0e1a1c3c8c28468832b1c54389870d0e1e43120a5d1cd160611940a5819680e70b3c0ca8e5922b239b433e8e9f1c963a7410b806d22a618bc0394195859e01bc581897d03d61a0c32f8df50c4a03540ca468383d6394c7178e771cde391473a8389018218bc14787b488d31c5438983610602076c4f74195859e01bc581897d014a1e144348797025a052e1c48e530cbe399206bc00f04ae0e5403b832d01ae0a1c15b800906aa45f4019c00f04ae0e5403c81990dae08948e68257059e062c3dc871300de119c2348465032a47440f58385032e126c24b81c7006a1a0c10b90e30f8220c43ae814b0846008c069801502aa37640198e2a8d070ff4716414b8f121e6c052812d01aa37640608dec80131c2c00440d7865a003c38780d70295196623291d1070a065a0c6c06f0319052e196800f04ae0e5403b80cd0e2a052c1ad830d038e00d48aa846f88b6060a1b4c465032d052e0078257072a01dc066832d00f2052c036818b0f7200e4834814906be0d6c8cb86a905ca06640c6c46f239a0b3c233846523a207ac052818d0f02000c43b807b100612fc6e342cf809601346fe418d814a1e043c2887710d2200c3cb84bf025a0e2472e414b84ae39b47298e2f22ae37fc737806f009a0e2425180c1014a1e14434879702c604b40a4814b2221058e069876480ef062c3dc8257000e1c3c6c98d9b1b1e362c19081e1071201dc6d2865f1b2a03e619380d7a3120b8a03bc06f009a001c387832d1b3a0da425180a50f0a21a43de807704da084410b82e31b2901de196870b2469003e03b800f21fe02749064077801e43fc00387150da61c34388807701ae36647438e6901f239e40b182b30e063924183837705ce0b3c2b58e8f031a3a4c32f8658859f2c4c1d28b6482c7035c007807701f239e487f8e691d0e001c6cc87150f1e0e440b18e930cbe0b3c724830705ce0a7453142cf9d261c4473c80071b32032c369803900ce441c0be8e8b0e0a1ad48058d7c82c739e40038d99019643fc7348715066e09f400c821900ce3924183916d02920b9c14e8a5b1d1d03e60038d99019643fc38a86d30e220ad43ac87531c920c3401a806702fa05e4746870506ee379c1b88e91054a1bf454040d7801e43fc369871101ae03e41db8163059e0acc3818ca50d061b140c683fb0e1e3a0c49d8e851cfa1ac464f46838e2a1b4c1bb83b707f63a042b5868282c703e41db80d700ee003c87f82cf0f1e0e443c681628f1f4154895916e8f1b0cdc1c891cd22da3294387856b0f423a048b58a84859f035c00383fb1b2d03e600790ff01ae0fec73340d783ce01dc00790ff21fa1c5406780d7242a03e416782b50eb21d4c172830d006a45bc0338149072245e4108919f0f8e21a43cb878d0f3238148ea804b23411e360f38e0f009648123a9c2b5019e4602167c32921fe001c6d28753059d03e603b80cf001e43fc00387150da61c343878d95056a1d64722878f006a45bc0338dff029205e402580d923a646841bb83911bbe) (ReplayFast.packedGroup 6 0xde412288a69b27154c1b44d9188760dda6c7c13b072136361e981a10791362e1f083bc9b1316546334d858a9e35e6032845e9aeb184483a4d3b8c1e41d269bc13b1a6b153c2934d27827615142934c678342118a617c43520e930b6308802291e71c6c35e48e581ba069a468c5a90ae1231e8558822914f19a445348af822e0baa414c6110c1e008a412c53709d2106c24f43c391e20f0c3a186cd8cc623ca1e1c3c311a21b3433688f287871b3447983c310521cec45788e30e161664337866b114e239441286e10e452096035806d07a20f5461646cd915e238c35e8c6711e223442cc86cc80270d3c00946cd8786209438088290e761c2c035806f00da19dc33086690cca1b3445388e5077e1b84463857587a21c8a1e1c06b00de0f0c26385750ae623822bacca3115e238c2ba83c309fe1a5426e84d708a90f0e1e18899194622bc4718575185e31f627f86970d2a08142fe4c498d2e02b21e1c8af11c630bc2ba85fd03e231f424383db115e238c617857518922384231870b00d601a4036872303760f0c3d488c7198b446c1de4205840a02b22bac06b00de16942e185c711c2237c2668574996303d40de4ca58492095a651c8f30cc623c2641c5530bed312645788e3185e01ac0378b290ae215cc46c85a5099a237c61ac53f0bed30be035806f0b1e165c62448af915e30bc3f18709186a01ac037859f0b2a3122617c8af185e22642d08c8191a2319e33388f09893238459488d8985f30743d4908700d601b461783db077a231c1f588bb073e422c47a4c2f915e01ac03784870b4a15c447888e10cce30ba457c8af18f5310e3f18703183922be62488c718ce2264385806b00da1b843918c43114e0f544578363183a31fe1df8c75a2361ea2624c70b18ea2394370872307a2312263ec6e118f5319e6338c7b91ca31d633288f098cf1c2c370872318ab0f64624c8a7188719a44784c358e06307444c4c2f8b262342616c8c7115e30ae1b183be9843086c16e4c1d80d601a45b2c1fb03752d5625986a09653132c2b94b2780de12ac3a94b25818e02b2589c01704a92c3639084969607164c1e34ae1876e0f9a56dc47d0902102c8214a15896a147c50a857f040a174a54cca991dae0c9476e4aa5805a02ec156805495330c6418b8ee0950b166c0ed4a5f806a023a52ec5cb09ae0dfa52dc0e1034928562bf901894230e1409645ff8ac217e62ff87190bf1281e36e90590046183c12e497d83d60e24096493b827e051c28d818891931bf432a47e5834a06a4072837e842b0b9c10a87e4918718d436e48bf8c2e1b7245cc0cf041121fe20a84130db921ee1eb8256832301b418e83b7032121e6165826690ef204c1dc4871852e08c2434c7430d79219e2e385f690cb414c2fb486394ba0b5242fc69509fd217610991e70596099242dc4b508a921662538f2a90af1d142e3848690a31dd433e84c2909b1aec391484b8ad2066a3acc59d0e4508ce10a82d10eb208ca3f6c59d0fd9212612b8126908f150426785ea9087036c0a3483b862a18bc359868690730ce48284831870e16c2416c36307710c161828722904f416412c481b862a18bc359906104cd204e39d86269017040c11b802290030e041f847fd881211523fdc5090c5a11523fbd05904b91fd61f987ef87e20ce427f42f186720bc23f6c42f092d1fae21890748fcb0c4c87282d0839b00fc0638305039a02323edc73506720fda3e7c01d213e09723e2c33901591f0687a85b08f7b014416685b08f731d0481f47b78e8a171c27f47598eb21f1a0bcc0cb02f200dc03347b584ca43843b980548f671dbc02a40a583de029203dc06900f50df6026837c8f6301343da47ab83be43c23d2c10f207101de02680768f4301b48cf479f894a473a3ccc06f24151e5e25692608f271c3c838478f83be47923c6c06924791e2618d913c8f0b1b7c820405580920152028c04900a1015e024805684cb0134132407d80d201f2168c06d05a1066e035819a88db01bc2364269809a09a2136c04d04d9099e026826684d701341354135809604d2097c04b025d04c602581308267012c099412d809604b2235c06f08d50b5603682d488e301bc23842d380da0b4a059c6df01651e0643888628efb21c440d476590f61eaa3aec869108d1d6643487b68ea721dc901401590ee00523a7c87710a11cfe43b87fa8e7b1fdc3fa473b8fee1f9239cc7f70f651cde41d88388e1320ec41347059076204a381c83b0f611c0642e884c8da7217442145b590fe16d2368c7ef10b51a0e3f7884a8cfb1fbc405465990622162315c831109118a642b882c8c4f219c368462590ca1b422dac85f0da100563a780148463013411845b181b2012c879458d818a00d4033458b8e1642a22c4c3cf2129161e36f90728b0b1b7c38445078dc2189a1bdc6e506f51416385873e8a071c2c39e45018e161ce227fc70b0e6d121e385873a88d31b8c28044638e1a161a1e6c70d0b110f1e386858a86ff1c342c243798dc218aa1bbc6e10c510dc6371850686db1b8c28143698dc613fa175c6e30a090b3e372837e84af1b941bb41d38e1e0f320e8c70f078d0706386858c80e7118403941af8dca416a003c0071b3d06660038d9a832f001c6cb4195800e36520c6c0071b1d058e0038d848297001c6d140f98862125a06bc1d30e42)) (q (ReplayFast.packedGroup 6 0x331a81ac6630cce199465d4e458a5a13242884e2f9c8a3e3a0dbc1b71c5e3e0a76bced71d7e053c75c50338b2e11a2815c6f50dd61bc46bd4eb582ca3ad280cc0cf0bf140361e582f30f2533de67b841f19851cbe28f872e8aff03942bf4ff984260c841324a5f818a297a7e5c03701b605c408f4fc789a2118a7d9c0b7094e01ea7d8c6dd208e3e8e30a80228ed31b9c3b4872888d7101c242846a9f23087c83c4f8d86420e0c3d84f819c4a0b8a754c3d51d5136660678209041e0d6c1af859b07b2366234fc21905091a7634e80ab0d3d3d4618b80c30d7246c27a4ceb902b23cda672c52f0a6614d46724f47899613a20ccc21303313ce61e0906c91ef0e0447b4f3589c21b720dbc1b703623c3a797c7430e453cae2ab82088f1f41d436d82ea8ec30e243c744c18ec213023b3c7670dfd3ca610b837c90bb0c6c89c4289851a21720ccc2891d4901ce03981989e4721b440784f09e2b18342834ead8dca3ab2789c32124413c3687a812c9dc31b9c3944edd83e205fa76dc4c909d13aee0ae8eba9daf059c0b081591e693ade44387370bcd3abe39e888891eb0f6447a4ead87ae40aa755cf471e920ab475b4ea9849e095a752c31506f901e60ac80789d471b6c1124ea185c60b7474fc3d107913a76109832304cd1ece3d988069d37006c010901506d9217e3a1885e9d33244c1d289009d2f102c23c457f8afe06b274ad09d04f93a4e1e9902a9d2315ac0cd4e8f83de0c9490940d983ca036409a4e8d818e070c0464e4d89b21f3620c86dc8f13160481a426d863609b21a4c0e30a46051a1a2c1eb02690d062c9847514b90cfe037865f042e0cfc1be82670f121f0c1a286d10d0d0cfe19f82d10f9a44dc36891b306921a1a19fc341067e39343434e8b875a0e8c5404e87876225d2742c4b3083211ea61ac5c70e8a30d2741c18b07753a067408e83121a03c45134e8381da03d44c94e8192b227ec0778bcc9cff25c4320896e9cfb0d940c79082837715bc84681ba9cf71a3c27f4e798dd21bfa73bc4cf0db939d62ac85ea9ce71b9c37f4e718c1a41d2737c107059d39b6011901508d20414734c1010411399e1ec808b0615399621384390045398e02080929cc3009c03d487990f2015272fc065058539260778e488a93152481f46258c4a1c142744e5d80ca061272cc5a10935395e2ad84689cab19dc3954e5380ca061a728c5970a7e229a727c4ab0d16393632c8e229c973c9c1768fc69c93132429784ea9c8f42042754e338e021f822a8c551207d38c67188e329c8b3d440da8f249c6338c479f81b51e25390e37e8f909c6738cc7c04e418b8e17ea71ec5a90add38de3b384ea9c6b1e044414e339e7206dc7864e31836206cc77d4e2f836a3c52716c32f043e09fa715c2cd025938a61948219056209fa713c7170e22389611186dc9c43403429885a71c3f208470ec8350bd1386e03683131c4538667d181b31f19385e23d84810b26150a70ac10f059d384e291841308a9383e2ef85bc9c1b12142478f229c17382c2ef85e51f65382e7fc85e31f61382606482f7012138161e281a49c071bbc3954e01864e0bcc10d82da9bff007c6ea9015023d0a461488edb052e3f2a6fec0cb0072019a148c2ab05220aa476a487d90fa21aa6fdc4470045319e26b8c669bf312242428efc82b73c0c0ad8eec96bf2d7c2b74df7818e3c0242cc8591e5e12ac79442158cbe085242cc4a310b137d631d82849be302f42518de29bdb197c3444de9866202b26f3c0d501b23bba6f1c04b24cd377e02380229bbb1d1427f4dd98b8e0fca6eac6130db9374e05480a70e6a1a8a6e7c0850615328e070814699030f5c84f48f7878a0cc41f84361878a41ea1aec361014e0d7247ac5a10116076a2c2c5630b09238e264852b09d516d630285b49133132444c48e18b56237e16388d98bd2228639b8886913314ac16384eb1022220a446c3e30de520f62cb87228ec7165c1b446cd8e8e422a2a1c4d708c5049e06e81a48243049c00b81208787150c46c88a111ea328c3668899114223d403580690a520f0c47185630a92223446f80ef099206f484784ea87871b3444c83c3183915561ed82c687871b3444c88a111ea0f0c0fc8dd287871ce441e8529114223d41e18dcf11ed150e3668899114223d41e188f700d601a447085290aaa150c2ae88e311be22342d581f90ec606ec3b2883491c323842ce8c808d9b1b3445088f5194737543a38ca29bab228481f88f498f741d420d84e891c331ec21a88d186d222ee36d90748d9b1b344708529114223d41e188f700d601bc46888e30ac615242aa888d11be236437884c90b662ca441187090efa221c287872d025204ac1ed8391117523461e188f70a52228447a806b00de16a44688821106a17a40fe8dd38aca22326e7c5e90a9a16ac46f4c5589a217aa366cc550d99372e19883f691e313441b446cd8b2a1c3447886cd114223d46e3c6df0e8e1c8a6e1c5a90bd137062c884d108d136f62d582c71b730ff42f448a1914231ea6dbc42f05d536ce0d083ca9b63022c24f4daf849e0b3a6d6c593011606840ec4da5866e1a9a6d1c24906f5368621a8d9f899e0db26cec43506e122864508c809b3720442784865819e21926ccc74b0e45365e3a586009b2b01940c448a7899e11a2450c43111e2229c1d788a0914f) (q (ReplayFast.packedGroup 6 0x68c16c8f45004602142fe849f019e28e203ec18b08ea06f403e81f319c6296c50b8a35231e37a45048d5117f21abc1d28397071a3132357c7410e8e1abc1938e0105c6088c2834bf99aa22fdc6e2866317f137165fb8bad058a1d0c3a38bfd17f60f8437383bd0e762224395868117ea183435d4d5196ca354433290dd0e8e36fa6a8cd430cd635443a388d299c711dc67182d90346164c0118d55887e127a671c2d903461c6c2c9847508ee3d140118c8b21ba2254645c357093e28e6023830e91a70e946a941f380fa06f40c5859308ea1c344698a17146a37a450481f30dc21c8c17a8dc5090e1b14357c2c51e821abc6458c2b0fc61c0c3318a3919c6356407a83e1037210047a64c8b8cc6322a357cce1146e35546448d5101ea0f847a686af1ea9372621883769b8b2fdc33186c517f107ce23a8a171bd2164c38681f29b7f0e946a341f396ca07cc86e889483e7127c51a8a09231e285c52d848305ca1b1410682f506aa1c8c643806703e646343328e80912b350c3358d5083e7369c6ed804d03e501f60de889500f936ee3318bd29b6b19941d28cee9b570e9467e4d878cc635b2646cc9107c235a24a4c6631ad5225644a84750b26323424f46bb8d761b0470085068d771c6c35d8333129132362c18a171bd21c6c71382e3064e0ccc64685050e9a339e22b8706991b0c3c10d82e306661b02643c18308ba05fa63fc0f509e2423c0dc407d91a6285c51a807c98d7280c61bc39f13e12e860fe8900949f0ccc35f4a3b9e7a0fec79f4a35802e069250bc0a705c600740d2407d837a164c24f843100f9282606e8124931b0e7c5cf40b797420e7c60b407d88ea06f42c9849f11a611dc386848300fa0bd417c80b70d8a38ea116c531131902de10680b70d8a08b413190c6845b106c52d818b01ea285c0d2801d01ba0b8c1978a09149e14dc29c8459057a060449689c5045a3aaa50bc18b083603d481f8a098a5213c440a873912fb07ec0dc40b78d8a42a203ec723141201f471d91c70d8901f68e38de9090e296c172830f0d8a086c7a082e306220cbc011812701a602dc07b80f101ea285c03e877b221225f422b820d1c7125f672d8e8912fa381a50bcdbf1b8a37246dd8dab212a36d205bcdef1bd637946d38df31bc2374425280b703de1ad40259232941302b41938de9090e1b147a090bc91a706f444ac59308ee068c16c8023077f10cc24f42638cc6199452041f39bde37ac6f28ddb1b0e129405b81ef064239820dec5830316164c23a84770e1a0b1423082e500e20bec17b849505fa02240428de9077e31fc38b8f4514b632141bb86030c1a3e041888333065e14141ca8e0b037a225464388d318d6337c6738c37041a1a041f286631f5a3fbc7e68fdd1fea07cc06084a504c61d5a44aca17112a28ec51a8a090d020f943318fef1f9a3ddc7ee8ff5094a098c0f680c30ead321e65887af0f521c0488d86611856321c3408c8c837b06f46704e0b975a2fdc5fa8bfd17321a048b88dd79c661982642cb651c1606f46eb8cb10f52199488d8c2b1909437633186651a8931fe38687230dc23d145b28c7f1c1733743328ce098ff062c37082c5037a31fc07a8dd78cca28ca63fcde9024e08346eb8de507fe37820deca37037a32225b2cbf30cca2fda1dfc2fb00e20efc705837903160b147fb8c7f0cca289c5b28c6c9c7733b486e4e399c72177c2f28e3a98ff31c45148b6586c631fc5b24ced8cc6199467650dd99f643663358cea9fef2f343328bd09c17068c611c2d900450efe17d8379077d293e7a18f5d0bc63d822f0c961073e252a1dfc2f700e2062c1628e0b1fee00740d180e101ba0b8c6f48333065e08342f083bf149e198c33286c11481293e51f866b0d82293a1dfc0f519621eb43d487d91022446c27584f10d9e0dcc1df861f071a0e5c61150c7947e19ac52741bd81ea0d8c63f81bc9fef3d140d24faf874a3d7e6be866b1acd3d1616b80ac9e830ccc3514e0b85ee160c3868f5f003a068c17183330d8242a22f0c5290bc2177c2f28e0b09ce3d122f0cf411fee17847d75095809a030c0f78389094a1f527afc2f71ebe425485e50c59766362c60a50c1980a199460950bd8d8642a2753c39f174938e671c85e31d4d3d7e17b83331c0a3d7c84ac717212942ae1d78a7c9ebf121c8ad4f4189ce3d7c2f08f40a15342a46008663180542a633586651821425671280229017091c405419183ce06423e7c0db0f9d39163758e449c2f12cc70b4079852e01e2846c4d71a6d383e2528e0e95c30c74570481b852a206a748c1e91d213a2e1d88e8a9cef1b8c73b5083865616da720c7451c8128460f58a109b5b0f4c6d650818e961b123d0c31d0f411e7e060879e8f2f07bc3cb4d938b2e364a838c59120e111ae251846a9b6316846d84df5866e37d2633c59518cd1e36058878c8f0b1d243c24f3986623ce22a4c7490a9139ee3a18e7aa04f0cbc813507988160baa839c06b00da30aa838c1a11f8d41b62b2903ea0d315041b45063879e0742830c3290505416e00e801704b5415610c8280a0a30f3c1e44dcd85623732421c14510860622824c4b306661a82820c4b90e6a175a136c21704d940f62e68542a0771d142434e4780860492722c4c91c8a14b4723503987620e944a65035a06a40e4336866b197140e681a8d650ce2) (ReplayFast.packedGroup 6 0x1b5436d84df1472463c17e836305f23d041dc86bb08ee315c67646bb98e233ec67f83e1105a1cec4448a4f0c7a33ca1dccdbb17a10be62c9854308c6131c36a86db09be28e41b184770d760ee417c874118ae36d217cc3b90b26118c36a870d0e460be42c984630db6141c67643b987721d046d543b98b26118c36a8cfb0db61c3439182f90cd60ee235dc4770d750d8e2c984770e1a11841b186bb10262d943a38c271b69204e3868593058a31c467f8cd507c220b4378873b11120b1c3958ce10cee1d2c3c0c6c305ea1c8a35dcc571fed0d8e16287431cf61c8c24384ff05f20f6c33b83630d7619942838c6d176a204c67446bb9b923fda1b1cbd118e233546798363105a1bd43ef87810c0a0ee62838cea85fb01f451c918f0b26118c26f86db0daa131c2a1847508ee0ee45168a4705fa3d0462b86ba8fb3181c34086608d771aec60c86650e92290463f866307c2324a35dc2c50cca292431e8a1901ea1aec3ec90dc98ff19946c346bb8a5607ec471880f0cc620d46b685ab0bd10bf62c984770e1a2fe417e802304360ddc24a86bb0c052fe65b2874b0e8e19946df874717f207cc8c782c50a5616ac63f8c8d01ea18f450c4c8d874a2264644c3e1192931fe37886770e5231e64418c778efa14325fcc3a51a2d28665228a1907c22fe2523c477148e31fa639c21b06ed318e73986ff0dd62f92523c47716ca1d2c5238c2785fa008c10d8377092a1aea5b2c5930e1a180a523c665180e2d945d789fb17ba237e2d5852b07c207ec46f4a2d8b26118c26f86db0daa11dc3868a47145a309c3a08c571831309e386859308c61b5436d8a2d0e460be461347d98cca198c1d287d91ad5309e33285070cc6422c1314bf99432204c51e4bb598ee344441686071bad204e1b1882d0c0e1bd44094a478e1a11dc2c984630daa1b6c51684df18fd28b63a186038e4616d617a86c4877301f451c859308c6137c36d854308ee0b1430185b5112a234c1dc874917f2086c6e48fae8773164c03e854308c6131c36d84df1472180c2da8895058a234c23b8c57058a0ee250dc70510e639ca469c74b0e8e1abc5da918307c220b439d8889058e234a44ac5b50c061b6c36a84c70b261c3439182f505f222546e486d50e460bd436287d91f5d225616286c51b920ee61dc8a1b112a431c07a88991b89286e6468d7f07c219ac64f43b998f234841f083b890ef04a428745b58c061b6c36a84c70b2616d43a2902505ea0be43628dc9074a3d7c3a287d98abe17da2dac5b50e861d047d787d90a0a0cc463147d998e63eba2dac5930e1a0b14391848709fe0be41ed85b51b920e948458f5e8b6b1a3c6e483b90fb221dc07a908b074a238c6508d671ae620341b186f50b6921de50d8a3f10ee291a3eccc891a9221dc6a143b99a2628b463c80f506c60ee43ef87d910220dcc30f84ee90ef0d8c37a860510ed180e26f86db08ee2ecc4ff8c270c062fdc64c874b18fd326e10d850699331b6c64c460397c214ac60a8be10b560f840fd88d90c05309e26f86db0daa309a64cd02505ea0be43628dc92151309e23b8c270e8631fe8548c5785fa315c0114c738666318e1718c5784363722613c5930e1a1c8c17a82f90d8a141c8544a398b26118c26f8a3898330e944a4c66512912fe601182fd1f5d2ed61d28d1e94730b642c984771471290633290dd14922ed407a866314812ed644c8d86949319943318d149473008c04483be943b0e941cb8c528fc30e5c62e46af874a3602301cc1507330b1c5f042fd887e09441bb407d88ea062c03e81b90e2e1d2c3a287491e8206f452d8a17146a37a450482fd0732198c23a8f4114b6285c6f48a3514120e642c1870d0c060e946c14399a31e318c1cc8dab074a294465080f507c23d543558f5287330e946be42fd858a42a417e8663058a305c5da83af20210bf65fc8c13048a42aa131c3a51ad507ce1d28d6e837b0b640d1859308ea11dc7a28023010a0efa0dccc19037a28d4504870d0b26296c8c784750d5e285c6f481f31e82098c39182fd0b060e640dc8603a31e296c0c582c508c21b741ca86030cc628e430687e1143a03d46398c2719e9287650e8a49184f30ac3408dd68fc3309c61587e10e021984340839718ad309e6138c9b07c61a047aa4a398cc619941cb8c5083731c342c982c50316296c8c784750d5e285c6f481f31e82098c2c186dd072a28e463f860d1ba206e46388c9919e5374650d8a4719330f846158e11149d06e60c5859301ea326461587e30e0606e40f885fc9933309464c83e30cfe3d5263fca39218e43642fb85fd093e14a40f8841b18fd28e61cb8c5a8733164c23a8a171bd207cc357918f14b6318c51c838d0cc60e62631c397071a317a131c39504c50e6663183991b05098e3708dd10cca098c6c38ddb01ea33b26e8c6e1218e37146e88ddb01ea43626edcdef1bca1c9c6f94dd1993e316c67d83e501ea37926e2cd691aff19ac6bf4d51810a322c0114c198316164c23a870d058a06f450b8de903e61abc85486e10e460be45fc8a390cc62ed660c8c17176a0f8437383bd0e76222439586811e2a302a671c3af14fd2fe65d98c15218a30441f0873b1112293c78a8c08949f19fc7014a398bee17f42b182088d5f285c0d2801d05c6471c52741f388ea140c19980ac837b164c23a847707a2)))) (q (q (ReplayFast.packedGroup 6 0x2f5247ec3a51b6916d663583a50b6923ee3208e788f031e041d288e88c0729241d2860291df0d541228306912b22546b348e98cce199465e48e78cee1af246ec39f0cca2e6a46dc3a51319235e3338a2091ab0e5c61948d38cce0e7c5c848cf803e399483a83790832094401148cd848a0d5416188cb94be0c3a462c3a115652306306850720ea094445ac40b004522ce1d78a6e915b326c23d48ab9cca41d2454c4df0346118a44fc3eb090d22765df8667180101a6034884e91370d5436248978b5642b244ac6711991224e3878dd49123327c60a488f8ce22f02427c411095e11ea3c0c6670cca2efa36ac4b30d4d19861cb8c3a8c070e8457545b5872e28321b1c397188d0be6540839b1745088e185830d06aa416c0de420587a206f60d383ca80d301a483341b986721b0a034c06907a211d40e8801300fa0ce436040898026008c044830a80fb004c6e780ac80d3419c034808b0b4211dc23a820480d3419c0dc85930e1a01f40de82f908c2088c03486e10e96180a111c2f9044601a645a836300d223721b1c663113901a6035806919621ea4331911b20e62332111c6e105f20b1411185b506c6198446a88c11126310c83946618cc20e9444f466180d601a465887a9223641cc1d288ce86c701ac45b88a906c60f8466287a88b6b01ac03482c50e8639ec3c083c30cee181c330884f0e721cec1b19073112232c44604363911e307445542f980d601a4459889b11b6232c6588c7520e506e603e82f906c6164c3a581b908c616d481242f980fa0be41b1c3630cca198c474436391f619ac47342f980fa06f42c9847505f2225c2318543098e1b5436d84df06c622545fc88ac912b131c36a86db09be0d8c03e82c51166234c44a4897858a01ac0348c85142e28d4504820d1bd223f445688970cca235a44bc665112e23bc51688c4915b199445648fd91fa22cc44d88db119628b60fd80f507c23cfa17cc593037a1d0c51c8463207a0be45168894947306f423a8a171bd20bf20ded067037a28e246ec66311b922d633188b48aeb1c3c2ba4def8e161b726f0c1fb03ee26ca6a4cde103f235242ce842f093e0bdc36041f983f2167470883d105b2022c6f28a471b61379680a836908d2102c60cc1050045291e20584fd004606740ec49d1876227420fcc1f90fc3167421d849f05f60de20fcc1f905b2384480a8de51c7630620fcc2d91bc207e42a98e11202a16741b484690bf2102c2408023015239a20fcce33108e37bc6f0859d0dc61c3c1e8872308c238e471d874d0ab607e474f83a50fc107e65fb89ff12ba07e45234e3b85b2384480a8e749c730b6470890150bd538ce16c8e11202a3792713c023023a41e2710c3a3138937966f08de49c23167421e8089093d1b1e363872c9bcb1674217849f05ee02246f2801f0902382e25986c0922307ec4884e078bd241dc37f4def85b237846f790151bc237bc6db41c786d211a420581c69be70e946b34def802e069a457c59d087a22ba6dbc59d1b6d37866f08deb885e36c26f0c59d09a2118c6f08a351b6f379406e8db69bc311d423b8de09bcb167421785eb05d6156c08e4de183460b642ce8f450046021421e849e80fb01f48334ddb815612026ebc3a1160937461d78a7096130e8458449d78746275a6e2c39f189d36fe1d189ce9b7713640114db5873e2e4a6d6c39f172d36ae20c84809b370fac28248258b4220926c3c4311b612096436880f104935fe00986c29a9312cc1998d4899371064205907484471d1c1118d7f05c5088e1118c9a9aff0c9c3624d6d8902354625986bc9a930b8c01084809a43191473c4d15886239c267fc43106f133ee122850699e70e44676c0e1034d327e1f18b9e99331b3c27547e187d61f8260cc663183219946014c939c9a1202646c24506f1322e377867f0e5131fe16082f3057d31c61d083971525315e38c86bc98570e845794c2780462ed626d86dc96cb1d2c35e4a4994ee0ebc5fd4a4797da2fdc6098e2117c12866061923290270e841d28b008fbf0ebc53c46df875e276235dd08710650ee63a585fc85fb1d0c243407d88ee11d42c9807d011608161dc8a19033e0bf404583d9040a086c35d802285fb204c23b84750b26022c50c819f05fa0f6436f830f0436008c12882430fbe199433183a115e11f7e3ef866b07422bba3efc3a115fd1b7e409847708ea164c04583b91432160c17e83d90e1a0c9c36f91c705c6033c47a849f01d2291c20d818b058a1f7c3a687230dc22d9467690dd1292292461547df8836062c71382c50e46121c37083db19da2d941de86650fbe198c86e8811148235aa5b2c6650cc6324a527c6651929292629b8d9b0fbd291e2188fae948314dc2784205861e0c9c1718205003223d42ff812294330f640ec81d708c6137c735830f0436010c011481385fa164c4094843a156304a36fc3d90dbe1c8c1938e2705c520b642181869027022c24f843121510ee604583d90b2611d423b81a105b236b40eb846301be3a7c011908300860c3a17ec47508ee0bf404583d90b2607640eb846301be40bc3a583b91916042410743b987b20ee401142fd88ee11d417e808b07b2067c1dc82e300460c9c18786bb808e36c21dcc21b00260c3a17ec3d90b26068416c8dad08c6037c6a88de91d3d01f62c98475058a01f42318543098e) (q (ReplayFast.packedGroup 6 0x427a817c36b205d239e37885ab11cd41be2d58c8aa0d3068482dc3d31f5940be8178d3b03f140be3668420a04b34540fc4dcb8796372c1e4501188720dda7fbc74701653fd6258847a884334ec2108a208ff31a5435e44219a760e9451c4015802a1fe42104ca98c1a0dda5a7c8211c792cce59986750cce2d3a599cca90cd22cca510cc1d14413fbe265856e9fbb07540ec80c701213f3609d83949f5b3eb43c9850698e71b8430686dc966f31cc3338669166d38f62658e3c996732cc3338669167132ce659867516d5379612583789a7710c469d808720ea18446f24d55873e0ebc53540878b42021c6aa4fb18c22183c6f24fad8c2215d279ec3a1125917866b685e09e5f12c42ec4f2b83aa328c0c14ee192c20e745d14eb78762254a735c119213d2f665ec8bf10b4e2f925ecc5ab0b522f6272dc3b112ad389e71389570a6a2f6a713c53d0a62254a708c3d31ac937c63288649181537ae2678dee9bcb0f4c011819d0ae9376e05485d29b6f01bc6f84d7587a60f226b6c3a5072e0e8c4bb4d6583aa0764063820e9a930e5c1d08a94948f0fac5234ccb8dc23cba663ccc70cce19a45a24cc7971219d46654c9f899e41a20fcc1f90cce19a43318b4096eb10d42cf878f022e2dd20e3c1c70cd2198c5c54a39993e28e25bacb7520e933162d585311d6e3b82661c59f021a32b62ad8370993709d4306863c98e72d8c33a8cac970b15643834b758b3e1b6c308860f18320baa59fc4351ce129263708e92919f0e5c1d1896c912f10ec73848138b0e31723f0c3eb07911ebe1f581d08abb159438345558a521c1a11ec52b112d088e3878fb0840b102c23f41f983f219b43378b3e83f3331c33a8b84838f35f43378b8681131d0427f407d80fa19bc3358b7480fb35943398b8480d301f403481c71782022472d41c7838e01a423e84b300fa02241d28bf91129022604481c700d2233a044c1c700d211fc03e8c9b149101a60e3807d00d21674044823d180219cc58b83d11c2207e42aa820504451556034807d1bd62c5a11ec069038e16742aa83d11c2208f41028d49044508f62aa808b00d2071c70883d100fa15742ce8db1047a0b64186823510251556044807d00d2071c2ae8e6a892b406c2aa4089838e01a42ce843b01120f447088db1040a1f843d74205840a0b6480a4089887602246ba8494838f071c4274a358e1e39da2aec7470dc616747498a350902008400f801b082e102c713855d06d101f6034807d18571d1c8484a6f8b56344235fc3290d7d291e66281d091af185436e422384461eba460c5b30b523432111c43b04451f863f0806880fb01f483347d98762256a3d7c1bd05d51c061d78a72837b06f406e83ca8aeb0f2c83783c8892b0f4c2ce843b1936125424f83cb010e0674011420589aa081224acc9b1bb631ca11ec3d3148e3792111c3d1092a088a044c59d1ada10ec64d871b093e120405580a918e6023400b81bc80fb01a4268859108c6062c454907100fa23046158089193e235c6db86e30aea1d0c11e83d108c229bc3d787a90e02406c3338ccf19861a043ec8e03058a3cf26dbc667196930ae034807d0b2210ec26882eb08ee22a4371870f093e00f401186110db9233630882390a0d071e0e38068918301a446081c789a2164483881c708c523061d2806920e2233403e423d9e2a08f44604a6f92fa03a417584410816008c46ec611047a141a466c667183a0f441d788cd14dd01f6332807c8f030e5c591407d80fa373c1d2807d077d071e2178db705d600f424f4089811211ec010801b1c4e155c0e340898e9602a41dc8f2b0bed01f603e878108ea11dc034859111523524860866507a2004c0448307046a30aa03ec78100d235241d2847511ba0f440e883e900f93dde2c884d1008e010c1754c7398e60b727aac4c91a0928fe2d090b693d727ac3398a3e98e7184463948e791ce1ca27a9c3a5170d210e40988429e8b0e9460049e78cca279a749c70f1d253d061d889629e7f0d548404f3d87b607426dcc8351b7242d2755c6810dde1ca2467c47f0042233a744c275071d3a063328c069ceb0ebc54146af8d5e3052735c3a5170e39a63398d669cc319cc58b4e5b8ce230026b6cc9b1ad91b5671d86d49cab16642fb406980d2419a726c5ab0e5132661d28a0c98870d643624c2d86f2141c21f8c2c940f19945a7406980d2310c64c85931152281a71dd1af0d8938e68df86c4940f164c38786e10862127c83a83790db600fc50349e78cd2279a6dac359015932660348d511b6a0e9464c86730d9a2e1a64cc6cd1acd0dce64c83729c6704ec2934db580d236d43328e330cd2422c5bc4e338e8e373e3348b789b6b01a46d9c3a51aa30efc58b8673180134261ac8351015933167c8838e997307ec0fb8956877f199465c407f80fe0efa65cc669162932c61cb8c4e945b28b45244c8587a636ca621c069188628846428c9b08f612cc5fc83a5147132160348c4314911f3620b87cc988701a46218c85193611ec2598bf9074a327e3338669168532160348a2c98d714b429b8d08988701a460ec6690cce2c3a5fcc7470d792a0672a86bc949329243398671167d29265ba8675197128e65c38675199128d63a38d50945b199c33286691675288658b86751781285e01f808e9413004c36248fda0ea096a330c8fd0cc2) (ReplayFast.packedGroup 6 0x336c011518588fa00228c1c6110a0d4606011819d079145fe0ce917d81fa072a6a4d02b1a913a2e186830f069e0b8a48cce8b074a2462462c8c5178945ee12a8163843242ea0a8c19702a2058a364c6c90e5945ce8a286c0a2db1c348b6516f87c20eea88fc19f223d45b626b86dc832b02ac0ca4f49a19a29a6195835a832b02a41ad415182a229a4174819482c3086c170414f9e9205840a78ebea21f038409f4b13803a2c4a682cd05221e347a8b5c12f00161d4a896d12d001145a60a0839295cf1b8436e86e1176a2b9a88bd02b222d454e1eb9152a2cf04ec85d91658722458619a827e994f0ce43534c65994e0f74632515f88ee125a8aec3af076224ba8adc3af073e2a5a66dc59519b53d5626d80e699b7137c0cf8cdb1fea0f1a66dc59508c6067c01143bf877e3d5466d5153a2a614828acc3e323d12f8e5f183a115a537461d28dd0a2af0e4c8aac0e30db9454e081909ea2a30e94529514f8a0e183c30882cf2297040c0115149826e06028a2c0a701521a9a8a1c6a70d8144fe19b827ea187430c004513d8bb212e4360433f86460cfa380c3a50e0139d62d58d0494db0e941d78a6c8387070c070817e961339d41d28b08a2772ed473251398b3e4054011810508d144d60d681d89cb3022c72c513382160b3a4ebc9d71e830e947a05131840617e27cec3fb07fa3e72541c3dd130526ae1d18a82933b26744d585b3133d44564d885a713513cf618a82889d1744547458f3c92333a2c1d78918a25f44bc1cd839d125944be4bb83ad1529246e1d8839f075e246a895cac307422f52797c3e307c230a2148c291055e0aac14c8ed294d73cbc535839d123144a606f86dc840308040564e759cea306a892c5a1093944861fa838ca23f137c2314d498dd2347217ccd551a920be26aac3a51aa92c4626e847a93470e945884997932e14b429d89a2968f14d44cc447388e6413256dc49b08e72b6c239905692732d1c296853b12712d1e5a38535126d265e66a8535132d30866109062a23b2d4c5ae852f128d4466320864b1815178637d83b10bc1445e3778d1aa22b3a2c4b043f7814e0fda4ebc9d7183544461018600a21f119465548d3874a234a886c3a5161d2a0637388811501442e1d88934a20f199446d5105874a2e7a881c39f163944065b18256a18b15846cb4f458a8e365a433c74510cd371e032856108bd1ca6378850f0e5134be05485da8ac7158c81f4c7d87da1a5c28046af8e8a166c63e44218abe1ee21dfc4cb099a33620e4c6af03920efc6e390c51a8d0efe0e48dc70d5e0efc6b38f45196607246e386af077e359c5238d6919d60f4c2108d2f212a3d12210c3bf0d5e07246e38d6708423d12852c21b2149373e1d28c06877f373c35781c90cd20ec449f83a521620efa4e3c3b1138d43fe63590fd8a62334a6e7c6af1b8e07246e74e57821a395a87dc3a3137542b636e8fa38c263e8a357d0ad074a1aba473c8d700451abe357866517ee42b41d888e69adb14ec491481d8a6a26f2287c81d0a1d1abe6b686aea1e7425c5e846af8d5e39863328e60a1e30ec44984ee180ca0afa6b6c3a5215927466b68ee08d5f32cc85686af13a2281a877c541114d2d8e11b82470045274621083d3212a19943398b628d5f42b45238dc713a219943574ea7874a3a9a4e8d0b10cca2742874c3a517ad42b60e48dc7215a4302872cc1b072e3192871c4d91ba9431686290d9874a2fca862c1c921623d4e1d889b2948f43147a990d903920f4c523839f163d43668628f5321b143761cf83a5173543660e483d30cd20e7c5238c4ea18f0e945e650c59ea607246e390c196f219a46b3477f8efe12f26d6c3a51b5942f63a1907691ab23545e2436386c62fba856cdc7214719cc3328b86a143030c35a83190ead41e6320864f15c940be1d28bca9ea740bc6e386730cca3d4c58b50778d1e1af2834c3590d81281e3398a06a0b714ec296899ea05f1b940e4902f0e863a4c516502f839201f25afc6f1099a16cc5af872c91b323643964dc78392371c5164fb1938e0e8c6034dc78b42072438783d31b8e01f603e86630cd219945bb4eaf9d5e100a681c5a90b56340a4cec5a90b5626727d6c3a313613cbe1d183970742246a735c681225138f62ca81a11b12384679783c69a770e8c4e14cb387a639aa210c3d308412dd62178cc2969f00842704b3783423842524c87f08a9208e8508526839341a40e44421834241da0e4c823039229243a08cb28393208c210870f07a6208c0fc8ccb03923eb2210c58708412b9e26c85209313086c0d748e7a16226da411c8230df638f2411d02f07a6208c4738bf71aa6428c65289b7075a2b9a473cd3b104638f459b8b75205e0f4c0fc87470166262460a8bd117c23eb40c58b4f11cd208e69d8822996742b4210482390462cda473c88111cd208e69d8cb31a76208a71ec9890841208e6638823147130763338ccc904740bc5ba8c1d10462cca4c4c3d320e63ec47d690751c7a141a411d0a3104614a429c90af0cc6262271ec19d2351262633389889047416c0c58e3d104620442659078a16f136436e41c98392427a856c3d31f5a06748398fb120ea141c2158520a12b16a4265853720e2208c4418e3d216a062c1ed9050a0e32044838507987a641c683884eaa0ef1e4c0d75073822a094c167507181d2))) (q (ReplayFast.packedGroup 6 0x2f6a912c4b5015917462e8885e932b337c29e8994936b14dc29d89b4945728ac0788a02a44719c4619521f8e2e310a6dacdb50d89487638b8865896e1af21a8c35104e20b0238ec71d0e2e219290dd1a70d79219684088651b2d445629d89a0937b0e84602499d8e3a1c5c4c2c2070c0124f64ce9115137901d649e807513094866040830ea42f105c2be8480a42b44a401152138dc60e4c8ab8e770281483683480aca417093c78a52098b3a10ec1b451a78972469a287c6f10a1e1cb2903c4c90de20b1c2d5852b0a1d0316390830a806b00d40625205a25a102c0044d27899e349a901ce510b2e14fc0228368a403167c17551ff8706357a7a1c6e5213e1c5436e4d5f864209aa058c0b100a919362ce837083673c0c79d81b31e8518fe6af864d15e62c1431f8afa9abf357c8ff8af10c8a2bb28ffc6410c962be26afc6490c9e19446af464d8c9a35ac3238d608c9b190c3268d76a3e300ac8f851fd855a01628fdc02b23c547e619c86a2a3ef05540b3816b1d7d47d671282daa3e30a7c02850338aa640ca8f6c365077523f601c88fca3d7255c4a985ab12c50bde69982f7044947a610f832f04f9434e8698039014e019a3c1c0cd0f0547960708140a3c3350467485371ac1477e257841108a944363178e9d0f861a0c329510383fa07ec48346338c8218ca5a2c58f0b86118a59ec39f074a2e4259ac13b030d1dde023877704b91d2659a8b430e92443259cc4a3097d2cd6845874703f11d2659e8b1d22062d0c2c38b4523be1d2459c83e30e0e15942a68529126a2cd40fe88e0a3bf440c8458b42a3b7092412b91d78e36422a881cb3d2205474601180ff213d442e1e782ce9907165c3a58c82967b442c5a186cd21162d0438d825723a2295c8eb8647167947468858b4321161c6c12b909f00861b345a08ca5167618fc59e844904ea2d8c3e78392a217476c8e88b3d0c8a442a8e8d1db23ba2cec325910b9682474488551dd84923c528edca570c92193c59e8b3b1e2a475e52b91db16821b345a191d72215476e328864d16862cec11f908b0e221c6c7388c73213e037c73251d78c92194459e91d71681286e264852d143613aa0b1c16322cd475e3278b3b1ce23c542138521026e03fc1c98391188a09ec85e83f4a3ab145422f51d38226156c1b651d18d9a2d0c2078b3b0c822cf413a844900ca0e4c15f813716c5103e12488cd2062141c1bd840f008a03fc01151cf823232025a4c6db08c60f1c20c8ff4926f2d2449e8537126d44765a98b6f0a72251a5a4c53d0a762d2249cc939223937563728dd4a39b19dc80e48858e4211a2369ce030da622128e5d00f0575471602388b4a11342242b751c38cda2aba558c6630cce2ac2606cc59072e3032029c0c300a5470602491f4a37f0954622907aa1a70acc8694871870e21c27e3c5911f8d46f605d8054a3731dc48f14e8386ca3a0a59bc595166d395e2cf8e56a363156c6e051af8992143271bce370dfd46b63a18500a34b21b48d0c80f1db544ce31d913ea24b096c88fc259220b0f5484f4ae183ce2b8263ec74318f941ce04591249f6b0f5c8994e4f87ae41ca665c70b199537fe2ca911e988b0f3c84f48f18b2223c261ac59718692b6e0108dfe814b012c0524a0b80de393a3eac04b0fa920b601c90a69033179c450872c90270d5412082c288431d142c791a4836306c421091b08b770f5412082568ac71a6c2804503a0ea233473243ed8e8a158a0ddc3d50e4506c64b981bb0e8a16ec4b9874503622e7c1d28502836306c43db8c3d0b1e3114266859b1416165c61c8721102606ec2ff85610b4a17244168061015a20640c180e901fe13ac0d3880d210e0fb42b7481982e2427a409c1b10f6e06ec3a285290c02165c8d091ac83631d140d885038ac631720d8c50310ae30f40dd87450ac218042fc858f0b2e166c2cc85a5188a30e48d08a0b18621334409880f10423d1c275856f0ada06c42428fb490271bac40c850c8a0706ec39a85fe8377204c0dd903b0e8a13fc19c83f10a060f3c882450383761d1428183b112e617dc0bd909f220906ee8d78c5b237231742e38c3d0b86311426685c90a0607c41d883a512e62e7c1018207141602b40dd818b07db063c61283ed20a106ee62285a5037601c43368adb186146e62f88745207d46be3a291bd0be246e428085ef040e46bc4b951b9a37a172439a91b8a37b1d1427f903b10be0ce4056820712e60ec440951b9a1061b028dbc3b112e546a63358c4e98931d1438587228bdf1a5462445038b3230c42f7850310be46a22fac241035d140e2f785991862140c3a280ad040e25cc2fa91aea3630ec462e51af876246b681f8c5c8a071d14281832b06721b0c8d445038e8a140c34b91a98cda316a847c4cb01de13ac84790b8a34f0cb42db51a58b8617f28d1c1fb0bd138e671c86bca34330e42968c3ca33f019409d8cc98a9e061260ecc1d1afa19b46644c1d8cc6307243ec87d1ce51bce2d486f2a333029c05486a2a32f09d48cac13d07253f6e09b83929f4f0d4434986c0887f10fc6f240c5818a0242216c60f085a41d27cecf9d1fb610047d349d18bc227428c8c13d0721463613883f48edb437c3b6518b87ea0e3a88bc6e7222d46262d285fa92cb0f844b24e7589921ca2695c69305c5048e02281229183230473a8d2aa30f) (q (ReplayFast.packedGroup 6 0x1240548da91b4e115428a85090a3e3c0c8fd8f050bca1dac3b790f510564a1409985bd1df60e0439283f6a52b36a46d384a3094a3bfc782851f23bd4a4e0ef831b00f14a460a48153027e3bb280fd0f5203e0e041c58eed02b204ca496cf030e0e05b437e892ca2d73c1c35c833b03e20344030806308b63c0c2f2816b055645aa947c5251e09491692285daa51b01e477a516b925642044914803900e200c884916a8eaf0e041c587571dd94a2e1f5928987fa3bea235cf01019e3bc405780a91dfa37e48ec876b0eea1cfc33e846b097a15a42ee85e30ba63c12942c06d063a449a941c13b25064a140c48f01250f026405084a3094a129c77f8f051e12477c8d382cb1df14a169418eb10132028c09d814907023c0425184a71dfe3c2422b91df1dfa18b431d91d91dea1dac14b90eb04d54a0e780813b0946129c77f8f0923be4a0c31d838ea50712942538f051e12018441c4ddfa08e377a940cda91b4e47c40288ef3004a08640168023208e3bf228dc51b23c949fe2538f08a3eb0864779927d043e3c1c110845906ee187492d8ef71de63be418482e723e949f6110821f1dee089c0668ef906120b9c22c8f0706ee18748fac2a114c141ee77884011df13ca610c82b304fd36261fd8efa969302f402a4879862e3bea41dc2192249206e06186b909851d8625892168eaf05542d8457f880e116477e457d80da3ca22bcc2951e0d02fe05f81e303310b061608ef710ba1f0c36886870cbe3bfc2bbc58120cd0b0625a8da91b4e0cc46f483c5019615fc77881df1dda436c52d8579010247d2044c0950c5e0a5442e87c30da20b0432f80891dfd0df6359862f052a0c540268211001a001410b8ef706620b7417182e5078a0d2c77787d30ede0154758837d1e0a12b40f4814486fb12d46f48f010196129c85081dd1de10b0641d81c5894e3c020ccc6b30c5e0a540a2806d00d6003477b8eef10360f1419882e505bd051618a804d06fa06643ab8211042e3bcc1728ef71e720d842ba907a81130a54029c62f01423c04257841120ce051477d80891bd23bdc42e87c30cfa014c241847a828b07bc0f38f050b023bba044cf01095e19dc19d86c10d6618bc050831504c236a46d380891dde07740f281e91de23bb478285250afa15dc0e2814507021b7413587c3169219f42418052838b032c0bb820705821c1c7818dc1202e2c12044c62f0cee028413085810b063c140f681e31dda3bc407080891c0a3bdc42e87c30cfa1b4426185af0d15022606580a7038a362410090cd0582427c04489188d373c043168315098a013c19d8da91b4e47bc25384a51e123c141658ef101a220e477d876124fa3bb2262c001001a21e2165c62d096a18ec77a8f07062a0a5426280ad1e02032c758840b05963bfa205c06f094647ba165cf0701963ac431d8ef5052a18b46d48da70d363bec93e8eed08160e2477e8d5f05962a9293ec44f052a18d431683490702357c875876b23fa0524427d15502811a6e2278da91b4e1cd4697857d11851316783863b1dea0a5418a862d06661a6c77b806d042e21741be87c30cfa12d422785d90bba3c0435c84a3098a3bfc241884ea4f70164758440b9dda18ec77a91a71df20c5431a8da91b4e3c04061927b1df607ac205527b8e6a1b742be872e88173bec8d38ef91e0e18ec77a829508ae102c6d48da724fa49ec7fa527da4421164758527b8c6a102c217844f0dba038c2be84e086930d2446152219dda056c91052798e4a176293bc4011de149d614c8f0690ab1a2c707862910a949ce3588f0083b7129c05e82a90d6a214402c408187b202040ed52718e8617bc361523580be117a88ec257213e3dae021811e9eb30ec44df4bc597fe0e8c4df448d891a0e8c1d88bc49e5f24fc33a898683e707cc6034ec98a7614f466e4e5386aa48d2636c54f1ca52a0e1f08c6c8a2b145436e451f8a3e427234fca8312c90a0e34f828292cb25944bc4ebb9d763b240ac8f6a9d7705b475d4c659e5e3192319c6050c651a7e34f82c2926f24dc88e494f8b42125a246c98b074a253a242c4851eb212347804485891e121477f47b3817a1ecc59c526f82a604ca934c4b724d149b637086e50432096a934d1330c76008422a52678a5644aa932c5c910bd498e1d28a78a43b0d5c1a7921d0159498601e8124a4bf121459c865f100b20148f9846ca4bb01140924b39890a2ce292cc3a514f53efe68d864f15993b567168e2906193b3628e83909bdb0c7c6f649dd93ba3efc1578ecc93bb0a8c1528ed4918f277492c456d8996231c2b649dd83fa07dc4ee5259924607ec47f5257899a143292ac59b04064312929c43506f106de264852d09d506ce0db81b2a49f154c6cb4c498b363122926c435193d492e37d8918a49305041c84f7f8e9641da788c275058106d678881b51efd491e32a86830f851876779861d1df949162ec858f078d490e26b81c0a4831c6c44d523f8e421c6c218849f06f234cc362523d84823ed291dc101027215140c252398e16235a581c01f09ba069458141d187a248e416c81d0a473008c0d183c8a46f0c34064808ea46b0f541208306a467173427f4d958a9e3652916d22d17a948a691489c4a4630ec41d289588e2f1c5c362522f859a04c2916c41f1789035606a8130851b084c1468268a45319ac4e95227874a) (ReplayFast.packedGroup 6 0x3c142828727192d1f26035800f01a61f2489b825f2366066c255856915c3419c77f49b183ce0f6c026806b058a0edc13681d3184a1efc8a691c9224e1a1457041c181c23bbc74f838b1df6038c6d48da70dba04dc09e801f0c720a948ef84551e123bfc25a8f011e0a0704282828f0ad61c9c69e89b10d9a0ec469f4e9f81c600746d48da7050a366631c86dc8e5f030478042dd85023ac204bc3c51ddd003e04b831101a6007416e8f09064a0c7c18c8efb1dee3be48c78f91078a0ed41798eef1de61cbc13e828706a60ad40568eb100563c045a4876b096a12bc00787579e0a3a4477f472f812e0b74784831f1dee463c1928efb078a3bbc1da80d307020e2c1f58eed01ce137c39790671e0a3bfc74887a3221216c43ab81591b310b7625b82dc9ba703841c583c085bb025c188801d015a0b741718ef706263be443cc63b0d420d6413f42dd862202b404b801d1b52369c16e876d050a1a8413f86a706b20fac43c8ef88edb18dc36e42dd812e0c4400e80e50c760b721e0ce9f1f22074a16ec2850d4e0fac75081d2812f025c18880d3003e007477a832306420c5418d8f091df63be477b91fb210602b43aa8ef11d62448c1da83c507823bbc16e900d00263bcc6e986a11e0a491c07184df1dda12040a98eff23ce1db474852479b52369c46151239dea0c4418d91231ded47ee77a8323096e3c22402c16d1e0512f62538eff090a12f432f8407100916be31783230536099c3e1867d0da216ba3edc33700560a1c06084b700aa496c3b580cf06b20d4c4158ef10fb63bb431d81330d4a3bdc813928b201d1f6e7789289066e36a46d3838b0fb60fdc7828725094a078c2f185bd0a1247ec1108637050947fe778812903be2844096817f1df60e041f883f7188a161c4e851f583d6012c060876b00161d4c19083171dea3be425b925b07fa033c77851bd83d6012c0608153000645ac3b5876f21ea49bc0968509001644349348f08a2d703048f1400383d6012c0608001000600ac0968ef3221238a431d8f09221b129c1929126a0f70a4c8de4ed58bca3b5478284a51037206c7834ed58bca3c1c40d84a71daa3c2225ec0c11dfe121425184bc9dab0ffc77d916b10713a961968754817302e40b491e29c1f04a40c14803894e200a6fec311063237f2401c1df009603042f286b11006130a6fec7551df1055e0ab8f02906301643b590f51061030605e80c11b3137b614d8f0690970b8c24083b51095366677880c31d613416061907a990b056475842ab85563be242acf07055e3ac2417c1591dd91e0e3b590f5142118761c28efa85e30ffc77c4089815a37a419a832b1dee3bd477c806d042e0bc405d80891d4916be191829b094212d4257868b1e0a3c0477f80bd081616bc261446f8c760a9625b845480bb0c7c78483131df218ec099403b8186033415a832904fe00ec237806680773c1c01c803b195200ec01c861d1de63bb40618ef1056a0554152805d12491de6778868987164a2232ac38b1b110a3e3588f068503030c93b417d870a3bb20bad0991515030e140817502fa030c78382a505563bcc77c83911b9905d61438f0702ea37f41528ef2850305f46d48da7050205d41478ef9056a0ca46cc428f851e05f2140c17d01863bec06582811e0a12d492d929a851f030c6c442818f063bb43bc86550c5a05f40618efb1e121c9c0f5845b1e06142c140882f051d0a060be8e2d1dee1de478484ad01863bec3938f070cb20a042578f011dfe1ac46f642818cb202740be8e2d1dee01b43bc8f09095a030c77d8727064a07ac0258f07019647d492d82811df20e043598e8f0d120b248508f008f0705f40618efb056a4a6a32acf09095a05f40618efb0e4e0c9477681eb1e0e116c781850b1e021ac442a428f9c1e3c020bec17d019612dc056817d06720cb494d8efa82fb11647838ef51e1218bc191817d050e0a3c22d8f030f060adc77c86fd0caa211487591ff04ce4a5c1be8efa851f49cc783417d9dea3c1c06587791e12321477c817d005e019c779803b051e1874939910c82fb3c1c317832302fa05d47818eed05321bf41c3826b0f861a0c31792730ca93216783862f06460a54359845b1e0632140ba8eed0dfa0e1c923826a990b3c1c35982951bfa11643c1cef30c3a44323bcc6571df212dc06580ad0672362232bc32d0ef1030e78380cb066a02b478084b71e121ac425a8f0509421e0c77c82ab01864a6437e85df0986201c3ae8657119218b479484590c391e0e0658335015a12bc77f84b51e0a12dc6d48da7056a1e0c6cc90850d7a23cc0be81750e321d2c3a187471daa3c0c776849b041a0fd422986fd0a1607641e28c851a094a76067925aa5370fec77c529988b63c0a178c62f05e23c2294bc0c31e014a561ff8ef094331ad450c433f89560cfa949ceed07163bea8fdc38b22aa051a3dac4571e050d260668eb100563c040578da91b4e028c25184a5094e3bfc7828f090a4a477c1a4863b07020a8c3da8ef482670334758802b019e3bc478080af014e077c0a992931dea04cc25192951dfe09fc14291df050e0e042848051059a49ba099c0af019a3ac40678ef125263bd40a981df005602a40538da91b4e47ec13f8285050e0e04028876b21ea04cc2848a48a3f702bc0668eb11e02033c77892931dea0884010815303be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c0a287d502fb071443c8f08828b00cc0be413581123be404e8ef5065200cc77681eb00da012c007801d094212d425784b70f0e388c7828eff1e12472432c865f1d1e1c9c1c0868d0c5a0a1204ec0331dda07ac036804b001e0e2404e84a1096a12dc3c38f051e124724747409d80663bb41c4821701123be40f5806d0096003c069801f014a1f1c3f4912705aa0f9c3428f09065a195c0568eb1019e3bc47838153052a144a044c0331dda07ac036804b001e034c00f81351dfe022477a8389013a029489384a31e01027625084b5096e386c782809d1e1102260448eef01ca00cc77681eb009600746d48da71b32051405584a1096a12dc1428e1b1e0a3c241c0809d813a3a3a0a2cda71b52022477780e51b3204d477f806d003e007422a81990a1212ac0a28f09070237d209ac0891dde039403680331dda007c6d48da7095e04d477a8d9908aa06642848385028b00cc77681eb001e034c1a287950f36417489b809d0ee20f9c1ff8ef101863ac40a282d505a6001419e8054828b1c943428da51e1104d625780891dde00cc77681eb00da012c00780d3003e085c1c480a50f8e1fa4893919d07ce0cf42bb82311e0a1efc2dc905d06890296884914d026a1fec136408980663bb40f580d30112066c2b48ae101a600cc77681eb0112066c007806d0ad2074c0a28ef50712029478282170096007c11584550a12450406c846710c508ae316833f1e120b2c94a41d3896a12bc782856b1dfd0516036800f00663bb40f5804b031605143c3905d1c36196400f801d01c23c240cc862d20ce3c1c77f86b30cbe1a1a0ccc0331dda07ac00780d3003e115428483852281038619b863b01c10516019801f0942051431d8f5508a9051678484ab15c102260198eed03d601b4025800f0f46097c884878701123bd40cc8337028907065528f06833312840198eed003e0074070863b028b071478440e1850a11541c0850901b102263d387cb0f46453410b83890f420cf41324033801e034c00f80e11dde01ac0198089028a3c24196833906660cdc77c8efb1dee3bd494b83b7009a06644d88f05192e3bfc74884a90eb506660a28f0901c6491a0a2c033028a3be4195832706523bec77b8ef503321eec0e0862d070609b20e0c033028a3be41948ef501c23bbc1958efb064e3bdc1db81d30cee02ac00f845520d614147828f070e4e18bc64e419981c23bbc01981451df20cac77d83271dee0edc1948ef5042e0224055800f01a6007c89b90df05aa066c32f8e16828b00cc0a28ef503230cd46c441458af2022401980e11dde01ac00781451e0a12b461292970afa3bdc1988f8d1df505160e292970112051477d81911d62030c94a419181120384777806b001e00cc055801f0a4a115431691ee828b4a5c0cc8f06811300cc05580a701c23bbc05081e903ba079c7828ef11df620e40619083066a3c247588ef91dea0a4c029c0891e0d00ce0e08ef5006602b4057822b100a3c241338eff07f23bc42db8ef9028a014c7834145806602b41fc8ef11bee201478485b71df21ad4253822b015e064477d81c11dea0384777806b06fa05121fcc8051e1207140708eef03ba0df41338eff045600cc05680af03823bd4026806b001e034c00f801d0f0e097c2be884b1ded0df64028f090382309477a426787f21c944028f09095608ac01980ad015e064477d81c11dea01340708eef001e007c2df84550c5a3c1c9398a0b0d1607744298ef1229a16dc133837d1df116fe1fc8725100a3c242558033015a02bc0e08ef5009a0384777806b001e14248358f0503d215ac3c386290b7d0fe64028f09095600cc05680af03223bec0e08ef5009a0384777806b001e034c593813d20d60fe478283b503d21d6c7484b27900a3c242558461045600cc05680af03223bec0e08ef501c23bbc071800f01a6007c22a862d164e49147824805900a00cc0c88efb01c636a46d388c3194d2c9e026806b03d21ec43c3838104be0fe41da8e90900b08ac01980ad015e064477d81c11dea01340708eef00d6038c00780d3003e007439a8f0503d23a7c77f84a90f0e388c12f90e11d220ed41718ef7100208c2115c03303823bd414a8f068067070477a872f100a3bdc250804d01c23bbc035800f096a12bc25b8f051dfe3c240f4856b164e197c3c5876b006608aa402c0e11dde20140f48470900b12bc0708eef00d6003c25081c11dea01343c3825f01a6007477f82e3076a3a44238c4b51e0908ae2508471080e3bf422c84571d623c1c402829b00b1064611580e31b52369c46181909c2f15a42408efe852b0a5414d8ef90eaa3ac20c8c01f04561cbc0708eef00d6003c0f381c11dea013470b8e230f960f6c00e8ea11dee085c3d0866903213a7e240847b0b26118a70bc9b11e0a12a477f8c979c2e0a924d8c52505491f262528f0084571cbc784822b01c23bbc035800f03ce070477a804d1362388c87087c9184b18bc78347c987b6070477a80e1003a3a8477b826d07021f224d8c0e1095a12ac7828eff20d6477a3e4c0e11dde0f6c0e08ef5001e00747508ef7070626c2115c62d1e12038477781e707b6070477a804d00d6038c00780d3003e005c00e8da91b4e1b743068ea11dee074c10b83b70f921e8416a82e50cbe3bfc0e287870afa097c143819b04b215a477990570456) (ReplayFast.packedGroup 6 0x30c77884b51e0a178c5b286770d7a1d1c1d78d4c817f030c77884b51e0a3c042f1804d089a2be45b28ae480ef3c1c03b82ab00ee033492d92751de901de03b8ef505023be4066925a80ef030c77880771e0a02fc77d82f100ee3c140618ef103c612b46fe80cd238e074c77b40bf895a3c1c0618ef1017e3be4195875480ef3c1c6fe80c31de201dc05081e103ba3bec7779273058101de6828dfd019a471c3aa8ef706563bec1c1885d0f7e47243dd91f3001e085403b81c107cd085642e87bb226e085c1f082d50d0a074e397857c83833bbc1da81ad0ad2160477f84ab0afe1e62026c72f05023be415a8ef5009a0c8c0e0404d85023be402681c18cae3c22026cf0705023be40e0875509420ad477a804d056e3bcc14380c31de218bc74e914d03a6449c0f1847083a701bc2578efe83830a0477c82b51dea0a1c78380c31de20c44196832b064e3c2477d8ef70c5e07840e2857c833712cc752417d9df21ae494b84b7095e3c2477f817d0432087c7798ef7054208520bec4af1dfe12d478284b71e124a5c007828504fe0a1c0cd817d05b9066e0f681ef252505f6024806f0632128450c91c11bf200940a2c409004504ce09a8f05094a03047148ef3005604cc25b84af1e123bfc78382a70d6201543d987751dfa19f426185df0f6904d625a8133028a3c0c25a80491df2066c22a85251dda056c0be876f038202b409a8f068383030419a832f066e3bec77b8f0903d601b4886419b81820084202840908223bf477f84a303360a1c716913f1dee3c2435a925e8337102477e802d08223bfc3d981578d723c1a0a2c4b508ae146477e91df005a3bfc78381331df20ab435c87b28267496c027c0cf1de2059c7148ef30056033c7788f01009e02bc007814520c2403c14387db1dee014478481330eea0a3c776867d0f3e24ec78241459e0e033c77881450d123bb20a2c0af1c523bcc15380590ed643d40678ef1070204cc2d88ef71dde0ff4716821f1df60d4c1b041359df20ab40278529014e003c6d48da705060fec77d838b030a24b4161826f1bbe117a05cc02b015e02e402a8ef1053e033c77c412f85260c5494b800f0ede453402c822b0292056c1c0813e814b0a4c94b869b1e0d027677681eb244102260078141027e142429283811e0a1c9c747879700ee0ed42b4808880770ca413e838b1dda09fc1c0862d001e36a46d3913310fe36647848f07007607149398eb1004605641578f01004a03048b587bd0ee61dd4777862b0cfa232425f8f030906115c77e8485095e160c23c409586564212044c1ad1ddd00ce0a4815b0be2083a007c095001e051477d400f80663bb402580a51b4e36a404e812f1dea026477781e5001e01ac3978e230cb246cc86f8f070c763c2404482730c7218b404a838101a6007c00b801d24e60fc41da8c271b32137c0cd868b03a6419c39285db0ead02660728d98811302540198eed013202541c0801d22f247a413e8ef91dee0cd494b80891df504be0198eed070e0252052c4a11e02128c052408987ba022204ecf01003e027422a80331dda003c0e08f050a3204bc758815b026a02840ef81eb1de23bec84181571df1097e01680c10f6612fc77f84830f11055e75880c11e0e47f435c82ad0ee61dd43af867d069619d425f4135803e027422a81c11e0a1464019812f1d62056c06085091dda003c06981351b6e02960528efe825f007c04e845503823c1428c8f030a1200cc776800f01a6030c0ab8ef11e0e077c401812f1e121e7432b867d1daa3be20e0c0c1003e027422a84db00663bb42d281ed094a04d4758845b0a4d04d600f809d08aa14240198eed001e034c0e0812f026a378a0e0c033105d027604a838100663bb400e80ab050a02661c38ef4812b00cc776804b001e034c04a84a1096a12bc25b8f051dfe3c0478481ed00de03043c591410cfa142c78184571dfa3c1c3588b38812b00cc04a905d0ee2097c75880991dea027477c817d02b6115c0e08efc82fb4a5c8fe8f06814b00cc2528f050aee485c073409d803a0294194817d24b5026612f8eb1012a41743b8879b21c2003c115809d1df20264052425f812a1e7433e80c308b63bc47808f031daa3be4052865724fd02760078ded013a0152115c29320f602760028264812b00cc776801f1b52369c1158efb04be025405081ed03be07940528f051de23bbc77c80c301ca3ac404e8ef5052609b422a8267118637dc029c0531e1109b60198eed01a6142428c815b0261099e0528ef9001e007c6d48da708aa18b4461826b1e121f0c35a867d0da2130c34585dd24f1027604a83350139097e0198eed01a604b40ab8c84845700cc776800f01a6007c0f58345025a142422a862d02ae3ac40ad815308ae3bc477e8f011e0e4a1c01680c1014a066477c8ef50d720ab431d91c10d82228c13a88bc83330a6c26287b082af030c22d81571de102960198eed0096003c069801f03320ca419583271dea3bec77b81eb00da02943979126833300cc776800f01a602b43aa80af019e3ac4778815303be04b43ea8135a0ba00048dc409d815a00cc77680d3003e00746d48da703da077c0f28f051de23bbc0618a151d62366413f8455050e142428c815b245e0162044c06d00663bb400780d3003a07ac0448ef9013a3bd4194813524b61d540678eb11de2)) (q (ReplayFast.packedGroup 6 0x2c1c0800d1dda07ac057804d1d62013c77c815b0111015600280af00a9022609682cd23e1013e0068eed000a013475880cf009e3bc413a815302fe0a8c445407780a6002c0008381001a3bb40f58005015e013475880771df2033c77881531c56478a03bc0530016003477681eb000a01dc6fb929480ef0e040068eed009a3ac403b90f502b204b203bc04d1d621dac154819080a73c040068eed03d60134758838100a61d4477c4053800a0134758800d1dda0e04067804f1de209d48de4033801a09841c6400d800a01347588053019e3bc40b3807721d6001402980331b52369c04e838101723bd4044828706a608c477b800d06463c2483e85230db9003605c8ef500ee43ac04e838101120a1c1188ef7000a014c06081c5019e3bc4057804d1d620124132800d0ea60e3c0ee8096811302e477a804d1d620a5c05c8ef50066027409d838100ee43ac3f3800500a6033c7788f01015e013475880490112222c118876f1dee03041da80c31df607846af8321221a0f9c3168f090e4a4512061c0330276001402980cf1de20f1462280d71232152446340c181723bd403b90eb013a0e041188ef71056001402980cf1de23c040198509015e01347588e011de6084c1448ff90692027c1918efb1e12433439a87251e0a178c2de40b9813a001402980cf0ef10276007813f000a013402980cf006614740c44077800a014c0678ef1006602bc0268eb1001e36a46d3876b013a3bd405c8f030a2e42740609179252201da060c00500a6033c778809d0d123bd205cc005009a3ac4029809d1dea1dac0678ef1015e003c6d48da702d202e48ec80c0813b1dac0268eb1052e02260028053019e3bc4057804d1d62059c02c405380661494782851d1e0601347588ef900a63bd409788071e0212942ef881a80a73be400780530caa04fa029cef90066001405780a7009a3ac40078da91b4e04ec28e85230a4a3c0c84e8e951e0a0a146fa828708a23c240118f07095a0094359813300a501de14380588067003c01981771de24a24007814100660134758814725060524002845702ee03442358eff1e0e0abc8ef862d1dfa02bc8ec876b21d60e041c58ef504620a3477b80c31de500ce0078141000a013401980539bee0622019c00f02820014026803300a63be2019c0331e1201347588f03001e051c0a092830292001405780a90676034410382a900b21dd433e881b0bbe3c142ec87351b1100ce78180771df20c640194077809a003c0a0800500a7033c0c44033809a3ac4007814702824a0c0a48005015e02a46d48da706761ad406882070552076c02c85df0ed63c143a785d90e4a1a2c3168a48800b0134758800f01123c040e98005096a12dc7828f0903c607b47788eed0066014c0bb8f030bbe076a029c1d3000a12d478281ed03de3bb2019c1d3000a12d478281ed1dda0134758800f029205b40a0851d1e0500160e9804d1d62001477681ed03be3c147788033009a3ac40be8ef503a6001477681eb1df637a477b80770ed643ac438400580a63c0404e808902fa3bd418a804d1d620a4c007814702820e040a480770ed643ac118826504d63bdc002862d23be1ff40568eff1dfa0ccc0e08f0880ef0134758808902fa3bd4149929700b1014e03b8efb03a602740268eb1011205f477a829303de3bb40f68f051072014a0f7cf01013a05f477a8089009a3ac428e85251e063c142ef812f100e206a03bc1d303d607bc03b41d3842a3bdc04e808902fa3bd418a804d1d620a4c94b804903a6449c0378eff095e02b41998f09042e18b4262421782fa3bd461283c2842b0274044817d1dea0c540268eb1252e0124036912703a70134758808902fa3bd41498f010ede064477e8457025d06460168b48814b077c778409d9e021f24782808902fa3bd418a9297009a3ac414981c5014a027477d84a710723c22052c1910a323c040268eb1014202240be8ef509463bfc05291de838b003c0e981c50281074e0079283028e071629281918f923c120bbc177028105f60be8191011105f6780808906763c1c056844d02f9022677c80891e0d070624287b3080e2d2433c876b0e7e11b20ccd2911de104ce2ef8851169102260268eb1011218b409980890c5e28c47844089809a3ac41578a311e12013475881d31dea0c8c0e091c7015a3bdc397832b10ba3bec3df90eb239218a43b580590292022477681eb071207140cc41d383a6113492d41d3809a3ac40e981339dea04cc78041e9a13a09fa0e9ca311e1207048e380ad1dee1cbc195885d1df61efc87591c90c521dac0268eb100b201540a4802d01123bf40adc45702b50706191804d1d621cbc25a84af1e023c1477f86b1081616bc0f481ef042e3bbc77d8ef7078a38041098ef28187380479c83c52019030677e8ef3017f08646ef404d809a3c2432b8d0480ef4a3c776404d809a3c1c00780770c5a18bc77a8e2d1dee3c0406084a70d6202fc77980390432008c202840908223bf492f8efe817f3c1c03b862f1dea18b402680bf014e49f413f40bf9e0e013403b862d1e021ac425380c10c5e3bd47168ef7063e030c778845908b63bf478185e5098612f440484af0ebe496c77c82a105ce0d2a03bc077089a01dc7838f010d62030c77884b51e0a178c05f8d4b08b617e205fc67700ee3c1c78086b1017e) (q (ReplayFast.packedGroup 6 0x4d48bd4299a13e095c0878192852f132429586f10b5631e416342958a562382147cbe117660a361f082c684531d0c5238266838308a48dd825a837707040dd428b84f20e4a144c5c90d3213fa141c527027a37ea140d0b504fb22043ee8821217d09ce00c801d023d09b6053820884d7127c2c984810931099e3f7848684cb0cd41f8425f83ae00f40ea422d841a029c1f8421789b6136401186db02760e4485d826f066a086410b82570e360f5404a86c5043208b2118c5070c7d08b603e8377045710c40fc421789b6133c092844b0401085606f8dba8427375447341ef888e133c371843708b2052c91d90bb213a008a0f6c829049e0dda047c03d011d078e39082ce83c3137c26e852083bf1b9489686dc83bb09d485d41db8d260fd20e9c5a91c3e15ba0e2c8c11ab5070614c89dc8377277414b828b1d9d066600e801704b10646414837682fb1d2c81141698e9620f2061c1150185056e28188cd105239946f241578c1a40420a9c10f06f5053e12b8391049a04f401141338276152c85d827504f209ec0a28451026505166c781af07e904ce0998135808600e40c24133804603fc892412f835e4332096d0cd0159035e1ea8dae81a3483c24f40c3849a442a060c2070bfd02e600f801b023902c60588a2301da2f22058c0ef01e227da050cce5014214ec29e8cd0814b26d44ca4005800a3c7478b82e71e3102866728d0d19ca14e466c409f8b4e348a04ecd291a0634f204dc09b1376266c29589a68137026c82d8990813714dc1164097812e3db40ac8eca812f059c0aa8ec081131d149328081930a02b203ccc090c8a304203bc76b016101be8fb8eba80bb133c90440558a8a229a029c70d0b26014637281ba809f10bc326404d886a22ec1b6403b8c9e2b22019c01702063f72016c11b1eee442a015c24d02360b3a012ca3f238a126a007c2451e2900360a7815d02da3ad2005c96507c61a7a002c0051fa20bb47e1400585de0ba47e040038932419c2c9849e8003003477680030c3a000c1c0804f1dea00cc0068eed009a3ac40058ef102a6000400280af014e003c0128dcd1de600ac02e80511dee1dac10f90f500a6379c8ff4025809a002c0164003809e3bd40068eed009a3ac40058ef102a6000400280af001e000c77c8313062e3bdc77d8f07043e47f4029876b0f823bba001c04f1dea00040068eed000a000c77d80251dee01747798219056200ea012c0031df6013c77a8033001a3bb40268eb100163bc40a98005015e003c10f80531dde1ef4012802b1de60ac417991be80070014780804f1dea00cc0068eed009a3ac40058ef102a60004051809f015e0c940018f0900a21dac8fa8f0c80a70f147028361035a1654040404f8016000400280a7001e0c8418d8efb1dee013c77783c51c0a06b42ca808105bd013e0068eed000a00cc0268eb100163bc40a980af106100ce026885480170004002804d1d62033c77c8315062e3bd477d8033053e002c7794033800a033c77c8001062e3bec1898ef706323c2418a8ef5013e00347768005015e02a40268eb1001e36a46d3863b149205642849281203e1daa016c0d10009000600080a1001a3bb400280af009a3ac4780928d009a3ac425284a71e0a3c2431d813480170864143804d1d620aa401d8ef8800301347588033009e3bd4000828705520a8c77c8ef3043200ea000c00d1dda01347588159001a3bb400080a50002013c77a80051bee003477681ed1e0a0794777804d1d6236a46d38135142a3662000c033009e3bd40008005015e0134758804921ae0094016802b01123bf2000c00d1dda001405780a7009a3ac4036806b013600040058ef71dde01441e2876b21ea2004096404f801a3bb493a804f1de6084c029876b21d60e1c1324053809e3bcc0268eb1005649d402a404f809a3ac40068eed02b2014c77c9275006601bc02780770eea19f4002800d1dda077c7788df703da3c140f28eef24ea0134758800f1b52369c50a80791dfa055c12f4079808e10248534077800a02bc026927a809f49d4027800480df00347768005015e0134758806d00d6026c77b8eef11ee144a029c00d1dda0014057804d1d62033c77881df00f1013e057804d1d6201248654033801a3bb400280af009a3ac477d81eb009e3be40678ef102a600cc77a8ded1e2500ce0068eed009a3ac4002804f1df2033c778815300663bec0578dcd1de600ac02987ab00a2002c3c14053809a3ac46e68ef3005600140068eed019e3bc40a98f0103d602bc024828723d23bdc942876f22d5013e019804d1d62013c14f829300ee3bcc10c8ef4809f0014057804d1d6201240068eed1df607ac0279127229a1d4c3b580531dea0e241154053806600347768efb03d601347588049000a02bc02787530ed6014c77e806f004a00ac044cef30432003c0a2406f801a3bb477d81eb009a3ac40248005015e013c8894053809a3ac40168052809f00cc77d800d1dda0134758800f00da01bc000800b1dee3bfc0278ef30436471477e807700a61dac87a8159142101de00280a7009a3ac4143829304fa3bd2029c005015e0134758800f032201446fb8198809f3bec0268eb1001a3bb40ac804d1d62002c0068eed03d600140578385011100ce77d80331dea014c03b8efd001e01b477b821f00de3bfc00291c51de6) (ReplayFast.packedGroup 6 0x2e7c1d8838283eb305403682ef17ee17a40fa8495106507d6284832118263054373806d05de2fdc2f4883710660e7c437877d20362e7c147831124ae2fb20e0c32118260bbc5fb81f517c214c41148c150b560702114c32f18221d0c1908c1303ea2f8437582ef17ee14c40368e070b4a121c1908c1305de2fdc0fa8be10a621bac37f88750e7a0cbc608874307b601b41978c110d8a0cec20141f586420cbc60881f5182a17443a1825e83eb0bbc5fb832118261c940fa8079038216a40ffcbed073e2e7c26b83b11a6e25720fac321182601e41778bf70a6e14f45e8895d1a4e26320e0c321182601b41778bf71ce621cc39b85e880db0c8460982ef17ee07f44ae8407038230541da838500da0edc43e406d838230541908c13080e0ed41c28e7310da1f7403c82ef17ee08a460081fb13fe07d40ff88b10b5a16a45f684d70b2a319c23186731766062c1f0916f1b1640741b3831f00d90ed60e08c15076a0c8460982ef17ee2f842d58296870b08a46008321182619041c241c1865e30443a1870b045230041778bf703f627fc0fe895d03e219c43398bc1162e23d4045902d07b2226c084921d03820c3a1dac2ef17ee07f44ae81fb13fe08a46008b75111d08a61778bf703f627fc0fe895d04522f441ccc59f021a0b7e2ad8d9c845308a45f0832f18220bbc5fb81fb13fe0c8460984e3052e16942d585a7182a2fb42ca8dff19960f64510815b05bd08a61978c11076a17443a1840705de2fdc0fe895d03f627fc84b8bd10732203c2a78409045217345f68f470d8a38ec20d875508bd08a62a785d10e8638cc5048228876b101c2278c09080a21ac80d82ef17ee07f44ae81fb13fe425c5e88399101e1f741908c13182a01e42a784091c662e7c44886f317da165463383b508c5102626386db18f50e6620382ef17ee07f44ae832f18220c84609886d11020e7c2028b9f181242f460a884307fa07741cc440785de2fdc0fd89ff03fa25741908c130a6214dc8798be0880b10141908c13073e2e7c1778bf703f627fc0fe895d03e2192453e806502b603f409b817e880b0cbc6088321182639cc73c8c15217a3022197c3210d520cbc421431986420c621fcc0e912f90c868458741182a1d1c608855506420cbc604869d14fa19fc32390090aca0fe21c1c38312b90ffe2d5881887f30eb44ae43e787c20a521e1c43b085a41d436d8611240222bc60c40158c0a182c00a43b59d062eca190c32118210df62e7885e864342a43368d1517810a5e5e88be109921bac1778bf70a6e0a5c2f48c77106d0a5e37d8843065e0bbc5fb83fd17c22f4419080a9052e30543a185ef0d790c865f08bd105de2fdc14b832118290cfe1fe81d286471d0c36243218e861bec12fc843045f342436240798b4a3054373807883431ff422f407985de2fdc03c85090baa08bc0d085290a6242bc60941a180f20bbc28485d5045e06845cf839f073a304c4ae874720d906861778bf700f2305428485d5045e0c8439688830efa221c39b81a121360b748d189ff06460bbc03c85090baa305411783210e5a221c39b81a11766426c441877d11021f740c583bb0d9e097a191c2ef0baa165470842dd898e097e43b839083430bbc5fb91a313fe165416e8e3d03920f4c0d081f109ba137c12f8c2307950c8660a83db07fa0f844488bb305ba20dc43786cd0623304c42183b11d12257460488fb1802056c09b81a307820e3216ec2ef0bd22fda117cc1505de2fdc608822f05ba304c4218321073e2f045cf832310d6406c163906f07b60c4216ecc150e0e15942ac82dd17a108be1778bf70a5214ac1178bd08647348437f832318110b761778bf712ba07f414a823d07c203a40778bb3166e27fa117c8f1086a42a203cc37d12ba2f8403c833f182626341be895d17c201e419f8c1305ba0bbc5fb853717a2133c84b822f0dc612d409d844f1b1e42ec0f48ca7066a48321c3c111086e0db216ec37d12ba2f8416e8387162e19cc51083b518010ede1c18890876b10c46c2438797c201e41be895d05ba30541aa839f173e0e0c85a888310de1b0436284b90e360aac60088fb070b113c604438387b6363a1bec07907621b34609433f8e8e154203ccbe1067e300484c8c13182230541778bf7089e302403c867f0ed214a429b853d17a225746d08435020204441b0c82920e90d260fe85390bd10d1613c8224867f19ac60842ef85de1e1460942ef8df60bbc4214337884a0da2177c2ef065f3044337866d21522c5c18d8bc0864b1f841f58cf28637091467f4011802225741d8903f1825004618d80108647192c68a8c00864319b4608431b85de30442cc866d17810bbe177856112ba1e1418cc3b118250bbe3a582ef062b17e484086bd1c761ffa188ce89181105a63718168845f27fc387870d13de08bc5d9818f17d90bbe177874b05e31b14178905285e71924362835914f90bc61ac884285df157c85742df8fd633fc218861104aa00fc00142dd874a42aa05bc0b7072e0e9463042d585aa35dc3408d7c85ab19ec33f8d7285a73a9c87242cd9af6360c33c8d8085970acc86942c1a3a2043c84f42af8c0e1a0431842ab848a3c5447c88ee8553486c36242a78b3a0da2036c06d228d0a8e5898e4683d30e441c9833503d10a860c781f707ba42e463a91ec853f0e84533429b8276)))) (q (q (ReplayFast.packedGroup 6 0x15c2018c0010a961c6c1e8806b01660f640d48f8f00623e2417a8570806300042a583d101660f640d4871b00d63e3c0188f0f060615c2018c0010a961c6c1e8806b01660f640d48f8f063a0b147c283d5207e0be414382e500e200c41848355016e19ac331823280d737643fa404b87a20f640d483f11f160fec7c74049846a090c0114027883a0e42000c0b307b20f541e887210e360b942a383df0e4a00041c28e51023a02e400e80db01ba01247b3804b0c160e142fb86011f2a17141368e6d164a0fd42db80af01963c3c7c78f8b1d8a0c5c0f5802700f603647c9404987b20b941ea80b30a8e000472880c704da1c6c39083df0e4a0e1408e80db0bee171459283d107ea079400e80b91cda032c2db806b0c16133c2ee82a9014603c402480d9908e3a5a051c0af0e4a14248cc846103ca01ac0518f2d1e163ccc78d8f2510b2012c7a840a381b2028c54c80e109121dfc3c640e19fd60c5c7f040499fbe3b8c8008ffb1ffe0ab4024832e81b3079407084a301b107960f381e51ee103667bc8ee5200a079425580d881e31c7c38a88c30d49038603580d91dca3afc76c8ee90912012c35c84c081b301ac0248027224e01ec8848f791fd60f8c06c40018b7e149400040c78e4202c638d860080ef02c44c780f512a900061e883d907be1c942a387210e36000486682090c0100061e880b307b216fc0d485c507aa04841ef85e30a8e1424390871b05ca180410480af0196031c0678e2f01e23cec79b8f4f1d72000407080271e960e2414980d921ea01da078c3e101db03b4078894c81c31c7c38a8f3b1e6e3d3c7ae8eb90002079c0258317004e01ec7ad861d1f661e347b1877b2212147c20880e08c3b120c2478e971ead01ee244807a81db03b40778ba887bf151c390871b0bee151c390871b07be1802305c4cf0ec50f7e05983d10b8e0f641ef85e30a8e0824067860b0746260a03dc4a300f5182e2e3826d07ea06a43058f8f031e3eb2305cfad031e15c61fd8f8a87bf178c2a380b30a120f641ea83d10b7e16942e385c503522fc44b18bb9116e07dc847818f17ae3e0c1c28e5104da082408e80e920ca16dc1fa8f95015e034c15090b91ece3e2c7c787a9062e0f7c8439141094615c22dfc5470b7d178e2a383d907aa1c6c2efd03f0b5d173e0f891888b970ec45f745bf8e421c6c2fb45bd8b7a28ac07780ed17a916f64cd891301ea25822b5cbb7074626022afd0fb17f5144e364916e8a071c7c38a855e898b0f748f644c387c20f7450744a98e36173420c8266860b0c147cd86b31f710c1635c86b11f4102ce38d80b306090d063358bc2860b0c141e883d90682106426283d50e3e1c54254848d0276144a254c4c3060a13141ea856a860b1c6c1ea84c309521c8438f87150e3610c467f8305093d130e26185cb0a0516e61d287de8b63375c60b44a9894e42a425486651f5d16be74c85af0762280a2d7c3a31d3116b64de8af28afb15f449583a314fd15f61d083ad12bd150e1d288b28987130c390834107b20f442a18a5b072115e65f981fb13f515ae2b5866b17860e94666456b997a15361d28bbe894f19ac33184a689870d041ec83d10e42150c52d87910833135c390871f0e361734919903d090e130c1f7837f0966106474281a5003a18d430b923f0d410d061ea856b068215344e8456b8a9e0d02078c56b142603c4481456b81ea03b44bd43418e360f5426283410af240fc18d82f886830f542b5857d0682140a2c0c397073e2eda2bfc4d70b9a40f452d85268afb1c6c1ea84c50af340fc29c456b8ad619ac3318cb1215115ae85483970ad331443328c5a8abf36641c945558aaa270c33289cc8aab19ac33189c08a732cf446a450b8726142c1c84517822201520e0c1c1146e07dc4db451389ae45b41c8860d0726142e1fa827103d1131638d80b30989140e00984e38e361b12262c4e3074a1312271c66d0cce138c9208d7c89c7199c58083a1098b199c1ea804c8987135c6f744bf8762257a131c263180512f669d8c02895b12b453c83a3124912b61d683a112b112a660183a5074635ac2a889c2894f37cc02644a598ea128224ad231092912861f087d0892b27141d18c04890b06941e34479899a16cc28644718dda1b9c620446d918234fa088c1010222008a157c6ef055d11ae3788e4c88cf11dc581440b8dd218ca190c01d06410e1e2ad8386880f0e2c13242fb85f64292015c3d5005505465b88150880b15844ce43b78a8236821dac725222d0bce37d82f285131d141444385899e480a1c1c3d7229d0d8e1e99180865f129c8504321802e336a0e1c0dd03850c7e00b87ce8633164c8af43118dca1b72179c6e71a910bc648d912e85df1d0c3fc4297818e49aa147cdad06c5097e02190a68453045c0828fa283ff166407c41f58e9639520e0c1fd122101e6089805480db2afc3278cea809b0cbc608806d009a0c644ae874303820c8460990bd181219043248c0114fa056c26d813905e234d2026c321182601e42d2829710860c644ae806d03820cbc6088321182642f460486410ab63004026810102b501e61908c13065e30440368743038239ec60484ff05e617ba036c32118260bbc5fb8c1500f201b42d585a903fe2f82036c3211826070437e8c1500da0bbc5fb81f517c217a41908c130dce20cc80d839f0e5a) (q (ReplayFast.packedGroup 6 0x237473240d58936484424b40d381a632f433a8b7881a719cc3388b4281a3428c86040cb8ce619c43a440b98e421c6c2b090c501670aa42fb407f8b8640ea03dd2090db63642038c55b009d01769118c5280af1c8406840558cca33f2000c3a5000100c62a78b350466019400e844f22cd00061d88057000202cc1ea83d90df600c428483d10e420b9402a820b129a27444aa8957031e07ec4be87ad0f521c0c408908722361fcc038895100f601740228c9e80f71c84877405d8702047406980db01ba0e447b283db0262100c1dd83bd0f2a0c4c3678367226e15cc32e82d080ab015c00080b307aa00c41e887210e2a1c6c02e8bad175629b41cf81fb171e153c8cf806500aa2cd45d48537212620544078739106a06fc6e191a30bda2ee42d28491090e112c1f78d37174e02b403f821680bb015c00080b307aa1bec0188721073e01745cc8b9703f642e43d6881100e21984423924d172219c45cd40718a6e424a02ec3af00ae000405983d507b21bec01887210e2a015406580ed00ba1d9440790b9037e2f9c5e480711482106c249849f177501761ea83d90e2a1c7c390805502761fc403d805d017249741c8801d176a0f6c8b3862308b2100c19d82c2817302cc1ea8c8d14e2035453a407b90821c5438f872107aa0f6402a8001016600c41e8871b017203cc06a8a71113601ea079c86d027629d40e98be911f640845f540ed8a9e07c40fd8b3500ca180a06ac4cb00ae063c00083d507b200c439090b90f5a1ea44089087212613bc594856f0a6e122c23085a5177a127469b84db24c1032e09d854f0196060a05cc0550276153c092804524ba0e442218027003a136c85d8283089e12d422c82610b4a41042858b3510d22c9424d846100f602e45f48bf30a6e15b205cc40b0cd6302a03dcbcd0cd62f4a02ac055193e109473b8111044242ea02bc00107aa0f6437d872113f2015c29e8537120227d464f839f01721bf40f7405787aa0f6436f83d907aa30dc1ea83d90df616bc05983d907aa27dc01887210e3604ec2a78065166a015c4fa90930e0a21cc9209021140234844fe4057993e349c926844f03de0aa488c89fa809704ec63640318df600041ec83d501d20e9403d804b00ae00c42d783af233e276202bc0e90df6059402b853701da2542018c04b00020f541d286fb01d200c40af81fb00af03544ab4031809601ec05983d507b20e9401880e9075e015c162818f233e29d202bc3af0762012c03d83a501d20f5402b8951233e29c206ad19f0c05015e02581e501e60ebc1d88001073e02cc1ec83d1041606a47c180d50ed6015c22d8ec281ab142487a80d50a3a3d92116cfef0d76468a0f2c00101660f6407483d1027606a40f280cb841a032c66441e58a9e3e0a0e9cbe70a6e2f22025c07b000202cc1ea83d9074a1bec018839f01d22e645c98b9713e214dc0fd80ef0996063c4a581d3174a153c00080b307b20f541e8871b05f236541168501090e08348d380a7009503b68cf8dd08147169469b407b8e4203a4877405d8e3e1c5446e8e710c1a44ea018c72101d200c402a83d107aa40e2018c3d507a20e941ec89f301da0e7c05180e9233e29b2008c5a90061000605983d907aa00042a4801100f601741cf80e91ca20f7438d87210a520e5c5f78a0317aa0ab406c405d802201ec38d872107a20004294805d05fe152405983d907aa0a3c1cb8c1b17de280c0c791710fc61cec381888903ca173c446428f873e004203dc01107a215241ea858080230f5402e83d107b202cc000854900f61c6c17f82d307c200442d2828f074a2834623818f05ea1282147cb9713e200c45d1401187c21c6c390852905fe0fcc2fd81f1002203a4728828f017203d4330428f972e27c45d1818f0352390a008c3e1051e2e5c4f88ba3031e42e437387a92036446c3958d8b0cb60042147c28f0172063c25290b885ff171c13342f58fc61cec38488890d8e15ba149c3dd01b10176000852900ba1c8438d85f70c021c6c1544281871a06e61fa832b037103c6078907483cf198c3338bc280bb0f4402e80010a52079a0f2cbef2172280a03bc66300990176000852907aa1c8438d854900ba17dc2e389d680bb0f541ec80b3000207942a4805d07c20a4c2de85bf0b4a16bc03b8281058b063c03b429383ca0f541ec80b30002152402e85290e421c6c14982ad8b4a17da149c3e105260ab417f853b058a27d2156cbef140625840fb82ac85270e941d1899b122626bc0c784cb2112128202ec5290e36133c1c28e5101d2047406d85270b4a0a4c17a83a50746274c336922900ba262a17ac3e105ea258417fc9010062255217ac5290bbe0b160fb85cb055b0f840c790b90f52406c88d8512852730d44eb4125803e006c092426d8db604f407341e5800214a41e883d50e3640fc0f281e78e42079a119c13b03062cd401b812483d71c8438d898483cf363c85d833510ce0fd20f2d0390ad503c6414825106f1038646e88aa81b3063c265908923d900c60c782808003000438d87210a9617dc30085c50062036409d802681b3081c05640c7866a42ea051cb8f140a03d460f40318002152c38d80b307b20f541e8903f051e00c4051818f0b6902e664c89f08147160403dcb8f074a30a2035c4c3114900c638d80010a960f4403580b307b206a47c7803105fe) (ReplayFast.packedGroup 6 0x17dc1fa817707191c0e5b285f88de7213c1c846ed87261b7e0a080db213d1b3e37586cb9a32193c56a46b38db6184c234869b82361a6a21ec59d09a64054088843d06e119e630a86db0c26044423443c18ada0f02330c8f30581196600981c888e71b1406484728caf08a492545ed86ae32020fac74b03ea0aa42f64229889e08a229ac6930159133626689510a6a2f1a266c52d0a76254a114c3a50bf21b441148f3f1aa209d432c86c9071d08a63658229099a0ec44cf44cd8dfa0e9433086cb045219e435982751cb619642668393071e426c32b8a2f23ca3f1c51246798cf2396a114c6fd074a1b2c11486cf1d6e196432b83b1120d1b3e33c8eb684531b2c33083a50d6609d429883b1099a08a43678659071e0e4c84d865723ca24147e389088d9f01343328958845309d433c895104522552330c3a50cc21b7c33083b11e8219e44b186cf1229198622482751fb6019415f8b631d020132114c70d0cc208a490946df8dbe343c29e89a88dbf14c440e465f89a2197a359c5f90d661b46347858b07de41a435b46cf8cb2195a359c5f91d121acc32c86c99f4e0fd2359c5f90d9209d41d283b11e82254c35989568d9717e4364c0650d8f0d4478886bb86b21ade22680ac8c670e4c0948e44835703740d545f98bf2190432586330df618fc1d291190b7619cc5bf46338bf2193c32586bb0d6e17e432586bb074a18cc25f46bb8d7617e4327864b0cca2bfa35dc275089201947ed82bf16c601242fc864b074a19cc58c46b7876224aa359c38f07260f6c09492068c7709d431d82be8d63151c0328b35040e1ac413890ba8d63112c056469f840e1f1223cc6eb102e11e2321c0650c3a182c321869f00451aae7ed86a590fe008a34fc0ff1cb91a6e08380228d1b0ec448640818ac21d1404044c18b1e1302345c58f0c011a2629a852d13251a1e1d889a08d0b09d47ed86e50c16084a33ec27b07e913362d984cd071e0e4c1ed81290a1d19ee195838e87a70f4c3f083eb23ca0e5233cd0b107ae320420b825704ea202c1c9845102811986371870d09a2235c9008437085e10948c3465f8dc61c347bb87f68cbb16ac73a465b874a2f7232cc1af0b760f3c372870f04ea0e4c18f887f220118ee226827500c60e3c1f780ac8bf318ec2fc86330cb1190e032860b0c8519661d290a88caf112413a85bb071e0e4c8668a5b041a439c78882bb22c6116c5b1865581b606ca31dc63b0c9b0ebc57846438c3a04dc011463b874a300c319c5bb00f918c61d28c028c5f455c8b4462b82761e446c746298d6e1aac662461d84de08dc15f422d831e08b2305c24702a518261ea91050bf71e9412b45f98ca2198c57745a9874a2ffa26cc4d921590f9606e811e84fb0f9437985a9031e09f229fc53f0c15057e2e0815e8bdb1d2c2f1c5990c01177e67683948bbb13dc81f45cf8b4e133473e45cb899e42b22dfc11306f516f61ea82eb059e1354269824d206d0d4e1a68353015916d6053820c841302a4104459f8b3e370423484d522690e161f78384828f051c0c2451387b2144a2d7c307061a03241af45818b3e155c888457384e60b3a245c6e5091515c62e885c70a9631f405682070bf1146e28d83908adf1f842b6d1e5072115ae264852d20e10f362e18b4516220f322b1c7e50799147e08588f4845b169c116433185c648ac19885008a27022c186450b87aa095a284c71b04ad13be3a192651afd137e00e8b4e89870e9402644c18b860b3225ac0ff220112ae103842088eb170c6ee42a788520a9a1abc115229501a6045830d09420d3c1ab85a103b202b472c84b108ea12ac745910b00d112ae00e82d903590c9e067832706bd129613c863c89430f6425044a38d961882250c08b061d12761f1829489271d2c02840158c120052248c52d1db5122e1e7817c890f165c92744719c5a0e3a21dc43b0b3a1e3a230c4350ab240fc38c88d0883b184410c8506882f007c640880b04ad10468c7830683cb2f640f28be68817163c2cb84e0880741d489243fb8e42427a1e8c66b07a10f7e0c78b5e87a319c466643bd8892008a1a3c33d068e2e2a1ddc6eb08e10c7680a82ea814342dc613409b8142026a12dc25b073e0e6c569425b95160ebc61f416588b20acc01c816504b605c418e81710566086401c9055026e0d84892425b8566096c82a821922c9096e10c82b308b2096c0b28039063a0dd422491d0871304441b643198632174a1b3c70d06cd0e163a2856286cf1b741a1c4df09ba008a19dc33b18a60ebc547433b873e0cd61cd8af2865f14dc560416582ca00e41598067014e3ca422c831d089e0b9212dc03904b6183447e42cb882e375204cc4490132008a0b2c2cb00720acc03380a71e52116493682190c7211241c890ed02ca0c76738883a8633176c3a28500862f14b429b8ac886130e6c5824303875e23fa17fcb050686299a17ac0df01fe31cc12d42e582e20b5606d814085a7037c72342d189f2413a166c7450bed0b161d284be855b274c1d18c16851f09bc15c41b587fa0f6c1fd81b5147508ce81380fb071d085e2968b4680d701ac2618a1e83cb2ff42d98bda83a71b8c3ac41bf837e279432089e0837f190c3278a4a82cb00dc90a415f89ae149a098cb790cd62e2a092c423063103ce16a82cc81e31d2c2cc86c50936032406a40ed81e2))) (q (ReplayFast.packedGroup 6 0x8163208141007608141d5cbf50b7619cc5b442058dce19040a0803b040a08a45d88bdf13fa0f842d5838d83f62362114c55b0226190c2128e9a840b19040a0803b03ca08144fe85bb0ce627a2102c5ab0dce19040fd91a311b220d430d83e1101e124463741e597be16ec3398b58837f0fd46c74141807617e40df81410e96079444f8c7d24ca170c05682050e9611ca0f2c03b071a0f1c1d786fd00760e342fc81410ac21c7405c81e50e9606fc387868b04ae427c2c4816301d22aec1d581b7101a11e456b81db8b1e1c8a0a0c03b02820f1c01d8661028308a41d7803b03b605040f2803b037e1a2c0d78589188a42c40b18abb01d2277c1d581fb0479076e01d81e520f2190401d864f037e1a2c0d78589188a42c40b18abd01d2144411e81da837f00ec0df83c7007606fc3304205890a081431a86490cce35720dfc3af007617e40df856103ea121410286358cce2bba0dfc03b0cf200ec0df81e504530e341d782290bf21a5457785f90e861b14334801314c10e3601d828b8c82193c3328af6837f0ebc01d81bf045219dc54d8aed07c2380c443873707c200ec0a086fd0d1642c44ef91a30022169431b908d15ad06fe37382290cee00ec320864f153a0f8439588870e6e190401d864f07c241e437d86fd0d1642c40df91a30022169431a908d15b108a62fc8b65007619e42fc88690bf21b04479803b03ca1a2c1c6909f04ae0f6c074811302c60a2c1d58141113208a21c6c03b0d16095c84f8d8f1c520e340b8817308be1ff4222860903291a2e34585a90c92498a345c6410c9e496233cc3c70cc3190432783b1124d0f1e1d883c68c6f18d40a085ab075518d683c85ab03b5176629b8abc8a37008400d82588a231bec0fd81be8963199c42144858c82193c3388aac845333a43248aba83cb0794114447d80b63d820a0c14115c50f1e4928649137d0eae56586491a210dc67e384b1011d0a2e320864f20f207940ed8899157908a657a86491ac5081665b864915550796320864f15f9076e37d86411f7d05063248d40811f13442c8848501ba0f1a02dc93d0756079201dc2290bf200ec371873900b6044c2ad910506f6162484f81990e2a1c8485e867906e2377c05f87030949016e39c803b0bf2016c04781410236041c7d181190dc61c2c3478adb094a1a6a0a0c11b020e3e8c3198204811f016c39c803b0bf2023c319828b0d1e0502047c08f00b600ec2fc90bd0db6184c0ed8437085e3e8c7fa847d040b113c102447da06616441e390ef0346426a047c05b007617e42c5808f0c660a2e10284cf0a8211f2102c5d50bb61a445b2408f8bf2162c02d803b0db6076c217808e83b740cc1b682eb0a8216442ea408f80761b6c81985f90b16016c047844f0ba9023e01d86db00b6184c7fa8591078e146c6e0405b8bf208a401d87391cf6016c0ed82050236041c7d1863302320a2c83387ed011d0a2e2fc8e7b00761ce40ed811b020e3e8c02d86e3219a1c3c51a85110447213c145408f8dc6023c033845f09ee15ec36e42058236041c7d186330dc610bc27c82050dba088c38890cd0d8a019c039447d8dc61b74389846883b7016c2fc8e7b0e72311487381db0d81016e01d85d90c66016c83387ec80b700ec2ec805b0a82113401d86330dc611f400486f28bb31ce401d86150c261a6c2fc838f0c6e0506479909e80b700ec22781410e72016c08d85d909f2405422f827905ca0e522ecc6330dc617ac36e844d2309016e01d8739089e050431986e3009e113423e80090dba016c2ec901480b710dc02d845f0e4200e416741418e7200ec11485f90c2a18e4359844d072a1c6439081410d8918ce371870d09a21b722ecc27924250fee1fd82ea8af701cc0a845118dc613b680a86dc80b710dc22f803706e100ee11485f900b6113c01d873909da1a3c330873c89db13b4348851089db1134276827b0e79144634984ed8bb2176c056874b0ac2081c345403b8bf2016c22782290e7219842fc805b0e721b94114844f007639ec367844d071e0e4c7ed873d07b604a433b869307ea02b438783cf188a06bc224863500c21b7407481730c121384263845f0f2615ec20d884d052213b439586cb0c661bb2276c8811106203c3be84ed0a222ada39ec63d11e6185430982c08cc309e422492690cc11ce611485b904521bec397c66510851c9e8d088808a6b11242708d98807700ec3a585350d221af2376cac50c9e33c201dc03b0cae193c32cd0fd19b9195e55b8531157100ee635852d0a6e00ea29ac74b018214d435e405b889a016c37685f9089e42f42ec405b889a1bb437d844f0ace17e411486570e5e09ec13c86390cb249a42fc8229232623cc360844900b61b9439380230e1344a484f405b8dca0d6c02d802304b244a41674659a4d218e436086e50e1e0f3c32c87088e5f17e473d87390d260e3c397812c8e4f0064393472f889e195c39c86e50c6a1c3c317405b8dca006400b805b0e5e117a39cc5f90cae08a422788f30d820e4c0a0c1410026036c0cc82ce8e5f377c02282ce829b401c7758f7d1ec6053449e472d83321382393c3d5049a0b3c01e8e8a87d30fa4056471f87ea0e42381c69323151bb6114844f0e0649a42fc87030d261a3c376918a8e13427c894911c8e0b006c56d46ed889e195c1e786ec8d9f1b9c36741778bfa) (q (ReplayFast.packedGroup 6 0x1c894818480b31bec008846f167e3c547388439089a183415986a90c32398c12a91b50546084420e84a50d26116405680af029218b41c0838f031202541488653108a1d7434190eb0fa61dd413480591da23acc769831305d20d2a237c01108ae39c2159c4311a2a1fac67f860f0b1a323421f815b0cf21a2c4a7846f08be0acc8ca91de88df10c468a8cff0b1a10fc64687eb0c1e19e4345894f0786056c23785670a33419c28c8dfe8cf31264135849f0966315a237c7eb0c1e33fc2188d791fb6153c158846f0d8116363f586110c1e1b6c2188cff1a2a19e4343852104a6093c346858d0d16117c1e1894f06ae419c344819f01cd1a3624c826b032a382a345c08d1a6645ca343c6790fd61b5c36d84311a2a1b840f486870d12117c2c680028d1314742b3468788760f0c08e46798fd6183c36b86db086233fc370867908be05947ed882c8cf333fc68a83f90a9e1fac308860f1a2a10c409b80230cc300fc220d1df0931047606d811d00861102321d145041918de50b830a8c6b09fc0b285b502fd17e621690750db618441c4444186f2141c22088288b4b20a406d8c45213e1c6c2d281b983720e3a2d2d13f11e515e6290860f15cd14461bc842b1859143609e83f889170b0c0c3841786b208321fcc393072210748b041778b56468a0a0c41d2175032e054820c8077148c1c940118bf200ec0a0801102ee49941fc83491a12138c36085ef00c60684065848b0d5e1cd420b92308917154c38b870b091648c220bc4172491122e88e909f08e741fc89441e58d620d220bbc1770bf200440a08f3f145905de01d85f90282004423981e524aa032c3a58b650d8a48c4196859b0e961b941eb841710f63ab47498e2902ed11ce06585f90022050479f803b07f20d2419f8472890b1a2488a8cd288e70ec479743f9876200442fc81411e7e032c358854703ea3cba1e5ce63006a117a0bbca9f02ed07962cd80b38e96151c0598f44819717e400881411e7e00ec065834903c90e36387848a86931d2c2b08d7910ca1ff2065c1410bf2004479f854703ea032a19fc74b16ca1b5407840118bf200440a082298e86081643486c50d2a34220f2c6410409062e83f8bb4802307940088f5303ca00440c5814104524362008c1e50022271c0f28011031605041148dce802300440f2847280230504008818b03ca16241d2855b090a2272160c667009900460c580110dd20794288833f0dfa04348588141058216ac1d28baf0ab601941f0818903e2236219fc6fd0a2205040c580110dd2079416085ab074a08a42bc8baf07c22362160c141074a08a45ee418b83ca062c0a083a517e616ec5b386691a85062e0f2818b138e062c0f285a503ca004416090ff03160cfc34383cb24610cfe34385ab09920cfc346923107ae41c441b888306920a344bf433f83f60ec414a83e112fd062e0f282c1071a0cfc678818b2162373a0c5c14103ca019468c8a45074a301c62283cf0b7618742b580e90f5a25f40c58574867f0e340f282c121fe0044374833f19a60fe485890c687f316ac51381fb2346236441a83a507b61d945e69051188a062c1fc433f8282004437481e50a1a42c41d28bdd00ca13241f383db1aea36340c5833f17d1143600886e903ca0e9428685ab079627ec8d188370a1f1df48d7450d828207945ee85bb07d10f2e26485ab0dd2311407488e3101a205c286438d8282079416090ff071a0e9460385bb16f619a46b4438d83ca004416083a50dd20f2c5418bcd19a642c42d5838d144d0f2e0a080110dd207941e590b1175e2f741f0806507cf16ac264850f113218d446c43cb83ca0f2c0a085bb03ca0f9c1f0806507d2226490382950c6b03a40948edc87d32d5c3348d1287cf05042dd81e5165619a464843cb975e2f742bc83e6858307940a0803b0bf20b041e583e91ea50f2e28881e5138e144416081e502820e941e592310b7607221e5c3cb0b4b0ec44c943cb87621c3c0a0803b0bf2256437281af079e16ec84a8247046e44744d680a1034604f41e5839320fa38a436045118582050401d83e90bf112464d9853713250b060f282c108e705041d283b112b216ec49f866913810b060a085f900ca0d440df401183ca00ec0088c8f0e1e05041d28bff035e0f3c11b8f590dca21fc160401183ca00ec6b186e71a820ec41f089bf00221bf42d490b1022628f484f81fb0e42236403c8a6e8023079401d8d631a820ec44df83e10dce1bec67491e1074a2ffc8588a3d03f6004446c82951a5a16948468d1087570e943ec41e583ca19040a0803b074a1f642dd8205876219cc4a041e58c82050401d85f9040a0fa40f28d1d1a9e0eac67c858908e50eae29886410076050426483a5181e06bc62283cf0b7642c483880e9149a1eb44be818b0f25079637e803b028219040f283aa890b10bc6bc43ab874a0eaa0f2c2050bf200ec0a083e903ca162423cc3a50cca01321e3c3a517bd07963208141007607941e38673074a2d342fa8bce878f16ac1e3880d101e406c6dc41e58282190401d83a503c90fa66c7844b07d20b768a29068840b081416e4473874a303a16ec641007605041d28c0f0b7619cc5c142058dfa0e9437381410bf201941a881bf0c8200ec10290b117ea2ec45ef828d0b562204441880f0efa0f1c5e78e5707ea0b721e3c61b1db5) (ReplayFast.packedGroup 6 0x1b8404ac2d503d1003602c8095054600341748011049e0d741484321924e191449542e985d20164003814d0546004400680950df60c842188ab086430c5c2b3845e862f094c11f8393027a1a1a174c2a300220034129823f05d2311407f868685d300348588011054608fc00383171cca04dc1744317800e0a8c00680110627094c096400da4960164003807300b2001c008800d08622ac40a6c14d15fd003600382a300220034128c251025b04b483a400d80b2001c00883f9025204ec00642a3812a016400380110df606cc118837b0c220e4c06d8e6506f105363228af681330de40084095800e025410c91611c5a004437d8099084e053473281370546418c8a982e981fe18b2151c011013210c41514099800e025410c827f0156458437d845f05d20c4c766809886270044129800722ce0bae22a801f0d0d0ba600386fb00220acc22a854f12310ace00f801b0d0d0ac613f8329060d025602c800700221bec04a82310c2245840a6837883670254925414d84fe399405591910133159c0d0409580220de40088007087204b4283801080e7194432483a5181500a66b8866916fd003637d8dd116120c4c42186691cd5001e0088b3f00e6116437d801100b2113c04a85670562183437080070c5e00443708073087218342138059089e0ac437d80950ace001c36e838104f249a40118367013244a407185d5029a00a4905800c8053004430686e100e610e4213827900b2113c37d80950ace0ac40038023225200a46408d15079606ca014c01100b2113c37d80950ace49a430686e100e610e4213827906ce0ac400386dd0046038c2ea9129029a02641c0800d8052003487b409580b2113c158807308b20252158d0170ca2079618b8656812b004402c809503c90aae7ed852083cb183431e844d23f20e3a04ac01100e610e4213860d0dc209e4011813708de025205ecf15002101ce738801080531754006847d127a3e5c7bd8ee7200600a405e83a90f79016602c801116ca01cc076801f03ca0aac15241e58022016403980ed1e7e3c54306920b00221b8437d86fd123215840574073802201643a58e3b16ca420403988cd02b6007c35d81e5056209242f682571c721c8425c8209841217f2158c01100b201cc840874b1c761aec5b2874b1c7212cc0ff868285571d2c2a384db027a149c08ec5c51c7101ce02c874b1c762d94840835b228a004402c90810e9638ec1ad908500e61b847388f150c1a10e4213823f0a420d9c2278d2f0bfa1c4c390870880e7004402c8b650e9638ec840835b210a065406691450e9634547388f15084e2c4c456807318e6113c22b840b0c01016e34d80d680b3004402c88cd02b6005c02d8435202a04740829200823b004402d8059086a40c4646837902b6005c4669015167e007c1558137023a04f48f282eb0e321c842ba82b103710aae008805b086a0de402c815b002e233480a8b3f003e0aac1c982b185620a9436042ab993e15042c8882280b7004402c805b24820d5436084b70555016e02c8011119a056c00f84170bda1634008805902b6007c37d82b3082e0c842ea847f05d213c42b3809b002e016c2468ffd2006122479880350695163620b801100b207240ad813d16e513c637d801100b20acc2078682882f0ba402c86fb00220acc20b8c8d06aa490412280c9061d105e008805902b6105c124837b035e122e06d8393231a0e4220bc6fb082e004415986fb091a0e9433a90f0882f01640088065082e0d5412282c2882f122c008805902b604dc207806505d213c420b85a502fd105e20b858c8b4b007c06e85a50f260a9447945a586a21c7a278d0bb00620ac42c6448b80220164032835102b604dc37d82b3119a0de4161841b0722105c1ed848b02fe14a407480dd07ea15d438d84f11502331a174c01100b2056c00b88cd0df60acc3708e710c1a113413a844f06ce116474b80730d5618ba049c1951c7101660088059012630bc308843505d20de412985a481270044174869304a608fc343801f22a6024a1a5c09101520682049c2e900221a4c12782530df60acc04980590d1a082c3548567047e1a1c1a586af07f2479432a46af876223fc324890e8d530044174869304a608fc34380590a191a4e008805905d20de421c91830a0e16962d283f88d1b42c43448253047e04b483a84271cca474409b80ff079e18b2344c50702a604b2343ce6506c11a0e1d28a2089e3203c2788b328cbb1b840f44653827a07a2321c27f227e1afa29ec379230639921a5c0a50c92190c1a5853d123d190e29b8d6c8bf310d42ad85f88c6b184413f838e819349ac06491728c5b321c31a85b52241163632186c08697337c3248ab886271bec58486030cba1c02174c0110df60acc151c6fb042312c42a1412d87f204dc4144059802239c478a8427025a454c37d8011056639c478a812d084e1484905805908b22cfc731844f0ace026c0d9c20b0c1a1b840038c732252038c0728ed703660c0a096d24b00b3004430682111ce2109c78a80590a4203fc62281370e3d0166008860d042239c422c844d08de0164100826901c204b2039c71100e61b12134c0fd22910846349827b0c7904b60088e71087211343068f1504aa10742528693039204b41c740598dfa0044370860d00b203842378f15015f04dc1c98165012b))))) (q (q (q (ReplayFast.packedGroup 6 0x2a32000c3bb01320814000853d01da169612780ff059d14f6227828a8a4b0934087910a870717ec62242eb8476095a117d0b11aa908161028007073e0ec44b98669126508161c182ef0e8608bc2d28205000e355429e8c44840b0e0c3a182ef045e001c10285a507060bbc6aa85250a7a0dec129823f05d514f608780ff0a7a18f611f86868a4b1d0c2a7863d00c21b1406785248c7b1d0c31e8a690d8918f62f791ac8c6f33fc21887eb0d8a34cc307826a8a4b099c29281868bb331ac32c428b800e0a2a1c1c5a50bb218dc7278383047e1a1c00f91528c6f18dc00388d311b518de2d285d9040a001c67f87eb0c1e454c3708cff0862021c3f586d70c221784248c3b3216209521d9cd790a9e0eca052c0a50c82124231ac007073e0ec473f4629800e18a2316c84723be1fb2145c6fb051518a686e86410c4b0e7c1d28b9c85170a2c19d4601847e1e4c0d186868bb318042ec8625073e001c34183b1081e259c33a89328c4b28b4300c2050bb216940ad8cff0862007c2fec5fd0cf11766003839f075e17622fec03f0d15124676484908bb32a443348a54828f17840329097021a156c72b84d5028d172e43d82370bd9171685883ba8a2f107c31243bb800e246a102c5170b4a3c5412490bd000e456c2d28e710872145c78a823f0d0e42f40038205079e372c06e8c44840b169459f8d151ce2106c37e85171e2a092400386fb040a096c2ec8881217a0eec2e286770b961caa2ecc80f1db62cca2e5c3af22b1171600385170b4a3c541248e71084e10e411f86bd0e36474448d45a5800e165e1cf858d8b1a2c7c3328b208b1b19a43398c4e8a4f044c8d8452384ae427c0cc8f6a8a3b279c4f545179b663454341450d889a174a278c13504b912fe5038b4b0cd233aa244c3a5161511fe3f68c5520cd03261aa9241191a091444d830f0e86032223ec637060d11be9208355048a472c477443b873e3a1a215c2491f690cbe37185ca8643167424d43178a8a133c2ce82a70a2d0b36442909e8497001c2f041e7873e079a102cf15047e39c485e860d0dc2114c10283f3240a1b7426d8dde840b1c3c78a8e71008e18343709047184d079e1d8896e825f3e8c31e4099800e3552044d09f0e420b7a008c1910b2e155c0444007800e079c04c80110492329438d82050b7602f667f81f88133026405e812f062d08e646582bc84574904477409983ce02f40038011059a09141258239064208ac00381e7002202f4166824b04720c8412280990e161b841d981f886431d0c3438fdb1c521b12166c01119fe001c0f382cd06270e9419742e9885641d2166c8690d2a06443a18db4817b02f400381e7002209d4306870b0dc2455c224800c83cf04bc166800703ce0044174831307620ebc1904313847e1c2c37083130c46377c8aa83f8856338b415842e980220b340978cff08750b360f3801124160b32160d129023d079e09782c1002204bc1d2804d1a2a079a166c011025e4092071c0e307210b061d282e8810302042e482cc825f001c00888690d2a42f404c870b0dc2292204cc011058202641d2812f04920a1c22bc04d082f198c809412f8582004404c8cff025e0e94160801119fe0cbe0f3804c8583026400380cd8e8617441174099874a001c3858011089e033417480990a1a15e2014c2c100510266008809908720cbc09e88290a0d0cbe22783f900210ba66f8832e819b113c0038011082e00440038191089e1d0c36285d1015a033438582e888770534324864515622bfa20bc43907f21b8409e88290a4637ba174d07508be1b6c28e865c829b05346b88667198106461f78697235905ee80a836882bf10d4096c06505d1001e1d8800680b319d45e1400782be016432280070cc62722003c011000e103c1d2807700b3016400383a5025a27344af85bb02f504b60c880590022001c1d28439086204b41248416832300440038c8d03220e9402680590cd22c620c8c2490c160dec07f8190882f0dec1e5c50701fe20a21d9d1df1492253c69c849882bf001c02c8011193612dc8fc8e89000d01ce039815b027a057a18bc3a5097e19143ec42c18cc619bc5be41b3939a05ee3348944829b198c3368cbe825f16ec0fc412d85822f0a006c8cd0496008a003c00700b204bc0068059025e115c003c12f000e00443448253049e0164115812c825f016400880071a2a482c0fc40af82f617da039d06703fd001e1d780590366492c05e80070ac2004430680590dc201cc07086fd015d01ce73880470c1a095413c84a522ea0ce41c7400d8ca219241d94007825e0044039824f000e01640a686510c922dfc0068039062e0ece1d989ca862f004433a812d086233020a6c059000e05340978073002200340b2824f062e10ea039c059000e01cc003805903670e94197412f80b2001c00686fb0022026421c81b30d12019c0538231025e18d2197ca7b0c8a29fa006c059000e00440068529065e10d422f42b380420aca197c3cb065e19142ec8ae4865f0cbc57443cb8ca219246a5853719e90d2e84f8721063900361a58011001a0164003843506f2093c11f8253202a474c20b83cb03f1115e1d88320887710ec3228afd15ca18a4566443b8cd2299220bc541076e2d84083857886970044006834b24950f2e83a82a308750d2e21a82e98ab6117a151c6d70db6) (ReplayFast.packedGroup 6 0x27e3728366813b027c04e412b937604ac62640d99486325462980d91a6102766858d590b66027204fcd03013e02720d8c257213e010c82241a58c720e4a0c0c8b91b2d02c62c780b10b8611d42b184b308f60f3400f81a481630fac03f408785120e1425580ac80d30e7c0c08069010e12441d785691521021e1cf858d073e060424883af0b762a42034c39f0302090c0348491075e103c548406983020e7c2ab4035873e06041218227073e00d4034824309220ecc2c6403583020e7c12180b100d212440438034816306041cf80690362317c1218001187a122461c8a1b01d202c2034c39f0302090c034822791b60ebc2158a9080d30e7c0c080692352316a043d23d075e2a42034c181073e08bc618824300d233fc0438d8707ed01a60c0839f045e30c462582430732425c61c85370002313c248810b0b8a317c739886d107e11bc0458db100d2209420d8227094508be1cf8181048619c46278491085608ba248c18111b50e660c0839f187a0e7c0c08243092230e41cc8b750aaf313c3388c3089231bac1cf81810002312c29886ff10da203c1218edb083612446d8846f964219cc627846f010d12461cf8181189614c437580010dfe21b44078edb083630c43388c4f06f2130c1cf8181186219c4627824f0cea2c82244d0970aad0606121818109123aa41cf83af0cd2103c52a4489873e16340c086fb0cca16ec19d4181873e1bec24886690cc602dc0c084888923199486e446f90f60fde11f82530dca345421887eb0dae12420eac59d00f1060617c800f08dd02461aa91cb045500d62a582030b36042c1eb8e41150a075401a81810b2e436c885803f0122029c1fb8c208b2f152c2e091308ae31d2c2e3857104cd147e009921901590ece101851e83ff34548ef81fe8193003c06440878dc234543f5843119fe1b5c30880871b0e0ecc12a4187830e2f1c2988bca8b030b640de4511829e148428845578aae1c6c2c040b18b36080c2b08183194602c40ea45578b36080c08685571e55144e33486671269124e386858f09251286577866b15fd090e121891a864f12841938512822f053c2764105822e0414414456b9b6222d472c4243873e46dc1cf82430bc216942b485970487178475482430bc20dc42b545fba0fe37ba239c473023d17163a1870b1d590146385874300a116963348667163915a61248cfe850b0ca41424469997211a2252d01505b23a8a02dc42d11ba016a206c3290cf501a61ec806885d3185425242d1881a0b420a7c60f05d1020e1ea814e804b020c01242138dca084a019c3d7006514ee3128c0c89db454c43d40998ad219ac04c44b58382199423fcde1121a07f45194469974227e21dec3bb04ad0dc62dd83bc8487090c33586631b890d36211904285c70c3c186834d05c5049e047847b024e0dc221dc34d0575104e385843a877b47742cb827500fa0ef43058fdb08261a3c09743bd84ea0e3c1c991770da20ef4364414d829a364a21dcfa309d9104e13a838f0726104c0d7837b21ce05c415c441384ea0e3c8bb8fdb0d0a104c5b144118e1a135c85643bd879e06bc36f83bb84ea0e4c372813d21c62d8a12dc69b16c60b3a0a6c437084a1a6c80a90328053134c34d40018002096c322865100520e7c12d80070c9602663318c4e8053198c0148d151e2a026412281f880530534014831b15ed0cde269852084b70004003839f0ad2000400386fb04b602da102c5610409096e003800104b6103c805428b9f4618ca12dc001000e10ea125c3cf096a31120abc25302ad090e1cf856884730b641124217842e335c29d89a4846b0e9403b4205886235e20c3c5370a5a2f6a04cc663238501b621a8c8c8057062406d81868003000403691cf000e00ac0008099040a01b41ea870b0e86074c11c828a8133001c1028001005601b414583551ca608e43f686c11c1623e2036c099040a00ac00392410b4a18a2015c205000200ac03683d504ae08ec12683bb202a474421291d2828f1a6c84f406d813200ae10285bb00560004003847f0ab61782015c20506aa000492086c1005601b40a3824104b6473c52f4147840a49041aa802b0d8a1c640008007046a1042015c001005632cc0038001028e00ae10292410002092c1208e53005639bc16c83bc846b090c11a90150bc2156c234855b066e044215ed093036e341a000c2bd0002171410285fb057a0d541208e53231e0aea2fdc2bd0002171410285f5057b0264102800107b2001c15e85a586aa003c12282bb201e0c1a29ec45f0892110a125c205061614f2000c20504961694000828b9d520a2a000c44d0001169604c824b800e000410283550d821a44125856b86aa394c12091ca849708141aa86c10d220c2c314423986aa0f5411c8e5280030814000824b0617003c18d80c884970814000835506161b0444d871b0496394c1208573035e48aa208c4110575092e185824a8473403c1208238857b001c15e453d800e43743388b3c861700040328205000e204c15ed10721b9096e20882bc80db0d54187830b046a34aa000c20500023aa404c4001800242f414540018776001c10280011aaa03b41ea85a480030814000801321010006000820501320f5400385fb0cee456c29e80070df60cec12d846b110615ac332806c8bf7004c360453d800e1bec19d864f073e)) (q (ReplayFast.packedGroup 6 0x440200cc00300fa28b40348007034206fc37282dd0032035437283068033006402f80350296076a06ac0d50dca023424f8423058209cc15b906685831b9484f837b0e2a062c5b141bf8dca1c2c3a185d10316447439084a919260b020d0c00300d242ec13881bf00d2000c6c7807d0ba21d0c02590830d89000e516862d00fa28b403486fb000606841a482da834314a404d90b10c1601946bc861d0342108c065802b0045000e03e8a2d00061d2c8408b6506b217bc19f8e391d5a12cc8614003945a000c03480070df6159c18f820b096a3eea18fcc8107ae040c8808423051b477c4a7400380fa0d2403490b10c1628b4003807d063e0bcc16e86ff011a21b4435880f203612fc146800308363b6c1f4434d895e1262146c6650ce62dac5c48b5b051a2cb218fc069000e01f4032814b0dca0bbc5244009a2ee0022166c4cf0a8a044c16643078e261c84239909e85b7265c332848483b7111c0ed42c988023eea150c87b05410b0662180d4815f02bc1dc417b820e046c3728023208e05ea150c38f06f606bc87382a0856f119c30b916c842f19ac10b42a187263f2c15c42858e2a008c21487cd161909061e783250fc2068c88e422f8a96219a0f3c07f0b8611d42c783ef16aa158a0cdc66b03ee19cc29b8b50830335143378b6682d716442a0857e82870e744a3407591ca15d2037c08b069901ae7ec84e71e9900d621992348017002c032803504923c5446681428017002c6d1803583ce1b3401a83d500dd002e117803506ea01ac00588cd08b2050a005c03507ae01ac02283d50e36079c1ba8c43045e1c84005801b04e6110c0a186c501aa066c479400b806a0f5c035804507aa1c6c0f38c43011a475c11783cf07e61c8427e842f0302082c00585571f563c9c7f98fed02d6179403a890a80d700d41ba83d506f201ac3c2806e80d700d41eb824104e60dd40f3822f079e0f540a18fcb02860de4035845b215d01ae8b183f30016082c390871b1c76127c16d855700d5090601a837503ce0de41ea8c2b00dd08be01a871b21160f548ee806e830342042a9818083ef19cc3358b6c83d715840f541e7806a0f540f391db00f9079e01a83d50b2d05ee08d817a83bf32541648b7883b7185c28a406b88da3f540358e4b126907160e283d11ad501ae7938fed091e3fa201ac06b0b9601ac01a81db0846253a0edc03500d6172c23b9066806b00d48ed85bb145900d62dd806b006a28e20d3c87b02db0924516400b834e002a0b3cd570cde2dba0accf230dfd01ae2dd806a825748dc183406b80d615740954155848e38520a1c2c3050a0afa095c257049201be03480d080d704ac037806a814b12444a2866b127d01ae03587850b7632940a180690149050e2cb806b02560554124812b00d6165c0aa83f30dca059c0a1806918ca0564034874b0a52428c28e815d03ee11ba0b3c12b00d6165c0aa83f30a8e06c40348c6502b3056415b908082ab15cc117805f057e37d45b24143863e050a09fd043013901ae12b8249048201ac098c6cd00f902964a38673138901ae035812b00df095c12381da80d7095c120857b00de095c12083f3049204ac10581a702620adc09f846d00d63e7449b80a50cd239a2035c3f300d6082c09582570482092403781a7046e091c09882b7027e458c2b3845d0d82055484f80e9023e006c10a80dd00d241fc0ef84b90966490c24c82a109b104c609f816680df095c120857b04ae0fcc105812b026206c4227806f01360adc7ce413180d604ac2b3816d00c6114c7d380ac80d7095c123812b03b6095c120857b04ae0904124812b02da0adc1f9820b00d6069c236813108fe079c2558d6a82630ec4339813084b70e74630406ba2c60fcc105910f1f9601aa0b6c20b02560fcc0d8816d02cd06d620a813080d701ac71884d880d7082c0da806a838b19b43358cbc834f0ec4632412b84ae08dc123812b029b40540a6412b84ae08dc0e2909f020e04ac34d842511e2069a095c257038a08dc1208247213e096c80a812a84b7095c11b909f020e111c12d41c5a13e095c120824909fa13ec0e29163093e28b20e2c54109ee095c11b869b038a112431641c584821b9492882c08257041c0a183f304161a6c21288f106d2175438c903f00d215ec63281c502563ea47f885332205165e03481c68b1b17ac04e412b8baa34340e2812b1ee5076e62283e51b9504fe18f813e82db01a4632415d8e1a076a0acc15d1ee2056476f415d82ba05b475e457b80d2251c33489ce85430a84706857a854331a461982a1195d15ee70c8f2082ab3dbc0aa8fa482cf15ec0b381551d7915ee7b481591d8d155e31a80d2834f069c6e544d987620e7450644ab9f321ae47d2446d9eea05547d540d981b233ba231ce1108c5027604e866f0cda19ac59d409d813a2ddc33a8cba813b19c43398b40812f027404b89a513aa266444c89b8882b19bc3398d6a858311248ef841505821b720e2c8c1038a11b42d38d2489472e2c3348d7c892319bc33989c2891321ec11d85ec858315ec00441a58dca0b040d881a4885b10b4290446f948634c464a908f19dd10ae5da84d900450fde332866315e10f3630682a287670114160425f8086416436e825f0c1e09621ccc9cd0cde250a121c1730725006e00f801b023d08be42482ce844f442c2ba804507c9) (q (ReplayFast.packedGroup 6 0x1c2c36e807518e60dec31182530163117c00186e500ce02a4524407580ea159c21a83fa80eb1c2c0058c7300ea02c40c081e680eb1b9438586dd0c1e31cc03a82a516c901d606b837b0dca1c2c36e86230e8a183c84f872103f2069c586405ba20a002c02d83cf07d61f848f28f910729016e07d81610e360b3a005c07500b61b940de819f047609341a1800b0b26014c05a81d5003e22a439981d0816b06f403a800b033e0554126823b06861c2c372812501b1002e0de80b500b60f3c0058383038a111400941c5864602d60aa80690389021605a830d010a0d7a0eac70b215906f6034815501a105a6001852282ab067c127825300b601d41e78600821732f469884651acd01d603a800300d205a4085912e818303fc087802280eb000c02d83cf02d206f4060870b0dca01d40aa8581033e0bec17880ff0f4a377c3e6849880eb016c0b48ea900e9030602d83cf001605542928169022603fc2c0802303aa01442d181bd05ae23941e481e30182111405641e38e6a13ba0eac00b02d2055402d83cf00d2160429280ff0046071421381ec80eb0f3c0de898900e9068606585d2833f06bc02d4169988a016a0aac05b035e0f3c62281bd043601d2098c35d052204c206cd059117d00ce2ca819f0065027e27f844f0a19016e02d90b1001501e6474889480b7016c06c874300f21734133407981b242f406c805b001601a4001807903aa027c0b481550302091a0b4c06915f62a5456f86f7099605a203cc0d900b6002c2b8806900f2168c0288a3880f3016c00585450226367c03c8721099e1b940d08387084a0b3c11b8023043a37ba0d0c1e30c4606820edc70b1c4a0cc206cc0d905163aa40df41438736316206cc00320160ebc001828b1d520e7c3358a8e80b7016c06c81430b161d0c34783f1069e1b0a0a1c069037e0364905805a81b3016c2cb858b07e20cac34786c080bb2bbc3388aae80b7016c113806906121d0c18380d9187630fc6148c4d141a092c02e8053045901760348ea900b90366113805b06121d0c183814300d2076c0298155067e199406c41db80d2000c75481db149e32820a1c06900062c040a180530cce2aca183c069060e000c24983bf02d2055475482478cca0c720b4c06916022bec54a8aa313ca2b7c3038365031e189c39d84c480b7089c19a80510b220f5438581690e86074c034805b0006091c18f88e902a90c7e551831f15e50cd6034822700b606fa0edc30706ca076c19d41f783ee32d20edc39b15f62b4c561824903b62aca184c371044e3aa41848c530cd63182184c003066a19ac18443718006089c75483708497092c61f4371867619ac805433f9d52089a18fc307152a0c7c56f432f8476051a18fcafb15a6279430285ce848f091c575431d95e60e6c6294307860e30fc37a8c58860f1bdc37c8d1a8543347c6a9852b19f90a4e1cf8671150d05560348154844f000c1498069044e43041cd867316450a4e1458181052508b61168c46852701a451c428b800601a409884a3073619bc591424b8a563132098c131160909260f28aeb15a614ac561424787363132113c069160219a453341f78a5632aa0c0c74305de18da0a1cadf15d62b4c2d3814282ab0e6c62e414395be2b0c4f28a9505262a8a098c66f14cd027e61d839b1585018e0318b430cda2e2a016c23f04a610d418e400b800644bc48d80038262050c1e7800304ea0e4c84f80db08924402001c00b0b0e000c0988143079e17d412590b102aa31140108613013e01d2001c00b000616ec0a181c90dca050c1e78c48800716ec0c081f7005a09cc0a183cf0006091c1f285748007000c0c081f7005a09cc0688143079e04c41138ca8805b050c098802d020e0a2a0fbc18102860f3c0fb8273049107de372813102860f3c00581810236041c2098021220106066228143826206040a1908b0e221c6c3a083bd0015050e0a181f7030204c413a838f072645dc09e83bb04ca18ec150426582360cba0fbc1310302050c13a838f22ee0eec1bd41438286002a0c0c1310302422c383871b0e82002c13a8393213e036c0b99168828716ec098814303ee162c13283f10656207a0fbc003038d050e09890bd0006050a0c0c13123ba16ec00180d082db07dc0c0413182da476c2dd813085b7475c84f41bf92923d7a0a1c1bf0cde050a0b6c5bb02d9082616a839282db05b4001856901a103666988d1701b2169c6a341df81aa0dda06cc1df01b1069e2409057041105b62dd81a702d90b0604e86cd01a50ade1eb86e5189109262dd807482db1b940b6824923b60adc845855d0e221c6c239801722390ade5c2824882db16ec0b6837a856b32246b7425b9a2e33bc4718d4683bf32541ee8c5281031584040412783be359a047c1270f9a023a124c0030b7628e211bc4db0bf5076e30284c90a2d050e0a18b2281f740a407d8500837f096c4e940638cea19bc66640038b76000c2b480032062000c2078003049201a41bd804500c621ec0d781bf0916047a0dfc4350005018e00190310006103c034800304920dec022887b086a047c06d8393037e0ad4031927103f106fe16181f905de34220d0c6e51bd503568238f3480070dc400183cf0e1e31140d7879301ba091c11b805f80461b9443f4003945a18b40014019a19a0e3a001c003003232041eb8103088e) (ReplayFast.packedGroup 6 0x101c280913f09be427204ac0030dca0e440f484df22c1022601b800b005a1c2c00186e50112434411f90cf04a60e4489f80ab026e141429088290632137436e4089805a02061bd807b82a60f2a01bc00b005a1c2c00186e51fb600dc087807b0c7e0204044808f84761a92044c00b072605bc0b88173021e044c385800306ba146c03a8291209e130412480888103000c31f800b072605c40b98113071e0fbc0a4838104ae06ec39083d506ba02041248fc91fc63f3c77480bb1e7901ee005802d072600dc0b7817102e6044c0018ea906ba01ec2608291049204c4000808985923f8a03dc00b005a00dc0878fdb0e161b9403d823f0d4901ee005802d006e043c0898fdb00bf1c2c372882903bd00de882807d001600b41bd8fdb0dca08fc129803710520d9a01bc6e50e16002c0168fdb06f600dc02d837b04a608fc00188290805016e31180d4808b011c6564037806e441403e4037811200b60058003005a00dc1e783eb0fc21ebc022858b05fa38b42e685de808b00dc00583cf0fc200b4385804501ba016c132824080b70f3c3d787e107d6000c716839519da17346cd889f0666412438c8a5d0d4101166228037806e113c0164037805a002c3858003006e011402d821921a244fc280871b00be05a403d801b010501ee001803700b60864868913f0a021c6c84f405fa32215e202dc045006e000c1bd827322c244fc2848500808b000c01b8e2d005a1c2c73b84cf0442035c13f9161014e0ca428087190e36011402d884708f9016e016870b1cee0884001805b0326046c877405b805a1c2c73b860f0d36016a022c70b005a39dc11084cf01ae000c8b085010e361c64167854102f500de016800b0e161b9402f803706ea0e4c09e81b11cee133c10e8045049e023a022c0030dca097a01bc05f00f609cc00d802d0e161b9404a84730c2e00dc02291d50621025603d805f001600b41c9813d023e01141bc40858762144c494407b80f61d0c02f802d0e161b94267811b03b602141ea81d302550216929800b00f600b40b585d10e1639dc6d5819100060c8c8d58321145901ee016800b0e161b9403d83d5010a08ec1278393036239dc047c87f0c2d0216285807b80be00b4005870b00061b9403d8375072604f40d884cf04bd01ee05e807c80bf4414005802d0e16000c372837b00be146c01d80d880bf0dec016800b00f6002c02f802c80f7106484f405f8e1615e457381a904d9016e1db802d801600b41f583cf0add00b6005805b032200b4001805f04e6023c85e827e80bf00b4005870b0dca01ec382805f04f21a6a03dc02d0dca1c2c005805b02360644001805f04fe427427b807a80bf002c016810722d1016e016800b0e16016c02f808506ea010c0d2408580be002c001809d011e09ec8c7809507aa021204ac02d0dca1c2c02d805f012a01f204ec50b03f1025630683b306ed023e00582090059017e005802d00b609cc001805f22c2023616a839080bf00b4001800b0e161b9402f80df01b607a202fd1690015016e372870b005a0234382805b07aa0cbc02f408d805a002c38580030dca023c0468094811f00b4005870b00061b9427b809480bf142c02dc6e50e16002c016805b0e0a017c36d82230d35017e02d802d0236041c37281d480b7016c02f802d0b1a023608d870b00f713e4058405b80be00b4083870b0dca01ec02d87050a4200b4083870b00be01ec02d8c7309f232a203dd209066e01ea02dc02d0e161b94047802d020e1c2c372805b0dba134c290802d0dca1c2c02d86dd05a20dda02dc00b00b600b202fc02d0236041c37284f700be48e4209405f801600b427b805f013a1c2c08d8075020e1b9412b9169213a0a1203ac0030dca209a02fc00b0dca1c2c01684f70dba016e00182a2805b002c02d802d079e1eba016d105005a1d0c83b800b00ea1b6c01681910e16000c37280be805b01f40168d1501f500b603e80fb00ea1b6c6e481e100ea1b6c07d8dc904a600b402f801f013e023405380a91bb61a8424084ff0e3203e204fc431069a09aa02fc6db1b92094c11f870b00bd00b607d802d00ea002c3a285990bee172404f83850ec2413459285e2813f00b426080fb00ea000c0aa809f00161c2c37286db109e067c6e44155805a013c07dd10501f642f40fc40fba20a01d436d800b0e16000c37281a7013a064405fc37b219e18ba04fc37b00ff146c396402da20a01d4016807f0ace134404f80bf09ea03ea04fc7430d1e027a05fc09d00fe159c59f802c80ff4414016828900160e141bd80750db6000c0de851b033201fc38586e5213e18bc05f8154837b00b468a807f805a3dfc0fc402d80ea01fc2b384f309ea16f403a807f0ace13d427984d106f600b451680fb81f6427a03fd105034e0dec0058003033206f403f90d122d106f61bd81a70006066428d80750aa613820d3c07506f6002c38586e50db6213c0cfc23f02c31b6c00186e522ca18ba07dd067161901d607d80750dca1c2c001837b20b2441412c8039008e117a092cddb06b649c207dc6e50e16002c00180fb0ace1d14092909d01ae14041c591610a06427a0aac5990e8a2c3482181a7164a1082092c37b00ea44140058003033245a206bc0030dca035a07dc3fb0e161b941bd905900ea000c21b911e81af1db489f40b594c219ac53240758dca)))) (q (q (ReplayFast.packedGroup 6 0xf54009411984de42ea04ac095023219c400181310b7e0dec07486fb0016001c0a283af156a2a9c50d8aa8828b025408c8671000604c40d786fb001618aa098c3b1075e247204ac6710df612342a18001012a397c1aa83a50ce62c3a04ac3a501290496147802281b30ec418140c79b1e031c06c411f83de14fa08cc3af05261bec00186710a71041613a8ee0812b0254601866d177d036606c814481f7000c8b340e58006058a06dc4d3054d03661f6800a819f1bc41f340bf889e14d205dc60d07f101d603a87f6816b150c46240a78de20ffa04ac671068100965678a1b157d004e012801280b734bc80c40019e2a000405f805b01260dda040c3a51cb5016e21a800186f200cc37d80a70002016c48c80bb089611641a982c280b7000405f80a707b201a401980db019e016c85d80948003029c05f8069006602d418980330df6246421c800101b20d5411589d70576463c04083db239a1b0205ac0bf014e0f6420d80690066000406d80cf1ba2016c85d80b50e02469437f40cf87b2019428388dd0db6033c171815b038645f2067c6db07b245fc06740db87b2141c8c186db1cca45f47ed819d231e08ac15840d987b20644177851e80b7016c15840cf82b610e4732882900b608e2062c3a500b1030e2678545071102fe01983130066029c37d80c9042102f66708177145102ee1d284cc816b1bac37483c6814f00cc341409d875e079204acdd10a5a1c02049c6db020a4802040c2d906c602043078376811f1b6c36b81e8810b133c2a2813b1045020621c842706c50166040805916310206336866f161d01f652c8675154d016e71682770b5d00ce754803280af09e41a290c9071d00ce1d78081006500de37d800b00062b142968ad480670de42188003010900b637d800b00064572012c6710ce6295a009ca610cea2aaa008c74b01264202005c6e50e16002c00883d70026016c01287e10f5e06740e480c305b23e8c21583eb21620f041e94025802200cc2d085c500260f5c38580030dca00b40458025020604540ea8057064e00dc0eb84110359015e08186e504760d5c6ef82cb20e500de04585a1064e075c6d88e590b060b42012c033002200b404585a100b642c41eb870b0dca0b3c47a81d90476083c0538025019e03947c08e66805b004c227801300160044858870b005a00dc0818115013e09e48b4402d802200cc00980030dca015c0818119022a075426f802d1a2a096202fc1b30cc60e6202bc0110066168402d90b107ae000c16780570332017a02bc0331a2a004a019c03300260044016823b006e11241ab403b875e2492019c011007600cc02b801100261b9420881151901015e008800b216200ec01980130006015c0168037022a014202bc70b18e61374276403b8026113c3858011239e004c3728037020604540ea887f09c1004e005801107ae000c00983eb08e21eba009c02d00221c2c3728013006e040c01d823b06ae377c3e6907280771c2c0058057005a004401b811500ea040c8588003032600ec8b44051832645a2009c02d001600448588003011e1d0c0c890cf006e040c8b485d100fa08ec0288331039e004c062408f80ae40d203ec0571459017e0d68d6480b70adc0084057805a002c00890b1006e040c11f824f0e16000c372857904be0b540b0403799020042016c87b0023002c3858003005a00441e783eb0fc206bc62283250f5e0e3c0d18219021e027c7164011806e42f4016800b002200dc2e8813b0e16000c372916702c607a4010837b04ae135c304805b00ae153c044405b8006002c016801122ce058c0108609230628b2008c037217a00b438586e5002244141ea80ff021e023c12b40118dca1c2c01b801106fa2922008c05b0e16000c372805f0332146c00884e101b1004603e802d006e016c02f80110016000c0c887430226049442f80ad00c2062484286c480fb00b402d805f0006146c0cc870b0dca03642ad84e08023000c28d819900161c2c37280d90022138202fc00b0dca1c2c01b8003005a064412b837b0e4202541c9816f218a049442f8a4880b7002c01b805b005a000c0c890cf04a63f6c31e405b806e002c01681910006016c005837b01fe044c0a986e500be08cc414822506cd016e8c1827e806f00dc2278037005a1c2c04e805b00fa441411d824d01fe027a03ec07d006e027402d870b03c231ca058c34705fd016e016809d00b6441411d870b0dca02a643f80c080ff0fdc250405b805a027401b870b00061b94054807f022603fc087805b032501fe04e80a902ca00dc016870b00061b94058876d016a01fc05486e50e1600dc005802d013a059405880b50d32427c02d813702fe073402b81f8816b427c390800305be011441d40b1a13e1c6c28084ff080e06140bf85f1034102a600586e5006e00b47ed80a9013a1c2c03e805b8c1a016c83a40a9801600b404e8fdb085a01f204fc3430425027601b825707aa3c5403e4089a2c643e459a40378006002c0168037059a058c85d8e2d0276459c0108609044208c41bd82570e4210741178089013a0d74013844b015a018459a90f9000a06d40b6819b0a6e2d2a04ec35d1f923f8c7eb829d05ce02d2044c0370a9e00b201bc70b00061b9401b8089219e02ac524408984ae0f54044807c812b095c38d837b02261c2c00186e5012a) (q (ReplayFast.packedGroup 6 0x2be390871b03521b0c35384b9015d06a684290c4834318fc0d041a780fe006c85141a58e96190a0d0c0b106ba0622022c07f02ee002c3728045220a0f5412b824d0476068410a819d0c12363c85d80e511262cc20d0c177008a4414074807f0016006c0ce81130cca067e6c08cfd1a3e05ac6a94191875a262a069c19f14cd013e0d78257071e3d24271404580fe05dc00586190342069c0228d8f2176039401a83cf0cf9011603f8177034242c400d8037034e0114005804f188a03a40d2404f8ce627b45b78b8d16ba2d4c46f8b2e808b42c400586190b12044c84f8721009e01140c8404f8c3219cc4f68b6f171a2d7459783e103f60ed42d588d90a52013c06941a780fe05dc0d0800b035e18ac03f81770342006c2df837b01d2002c0d2c67303472dbc5c68b5d02d62d4a0d0c07f006e006c0d0867314cd0686339819f875a251a0c8c83b03220e3a0c4c69d0311067601b801b00fe19944e783ad1601064612c83f506720ba20c4c0f31fcd061e33a80b482ef00dc03f872e81eb294407a8cfc82e32fec1d389ba829b245c1d18a5281b7036c88283d505d601ba0a3c14d0742051a0a6c14d14e105a60b481730e0d05ae44c83fd047905a60c3839080ff1574366807f0c320eb42aa407f8d9a00dc30c807e82c71124244414d8746247a0a3c3ad12a104d61d6895a823f047c5394125875a254a08fc3a31241045608a83a1075a258a08ac9ab125d042649383a314f5041685d85510e3600d2080c70721161c6c01a8243213d036e028808706f603660cc80bda2d24344924405190f6320408a810300a102761d683a11261023604683ad0742255a046c923074629da043c27300df02348b08208806f01bc3668003006e18641d190a8806f01bc36680370c321552042c05500e3199c246406f806e000c00d866500ab36fc0264049928e0e8c58d40378c3200dc02a80250b0a006c358834900910096032800303ba066c788810502e2371c206877708661adc0128087080a058a02ac06f006e000c032835100aa04ec08c81dd233e012c2a7802f019605a494e8e5f026a0b4c141839105521ccc8a1405580de08a403786cd006e006c042819b00aa01c43328d5280e30194001809d0836107c05e922d19ee07dc6558ccf0c0a40ac03840bd91361c640c8409d86aa199436082a10cee360468f809b8e4e11aa042c01b00de1b348514083906a22046de407589e2036a038c5ab019e186c30f83fd02d63872037c55d00bb006c024c619037d00de024803700a701946418487040e0d44912404980ba014c080855b006e0d5472f8049084a35e201bc03700ba01c400d855b0e0e0f42029c05d006e066c2ad8065030a062409b85b5019616dc0298425086e0124092405d825a006c30c82c080a7384c1b6403780de186400d8b75058100d60018298805f467c07e81091bf500b642384cf0a8a0b34371813b000e047c009865f026a02143858074803700b400d86650ce6000c1d78a62805b0e9400d8e60804b0194788840d04ea3f6c2b081f5006a1134351812e8037014c23c80070136009402e802d07aa095c11d91050086000c01b81b100360e4c0b2814b034900b623c802500ba014c1ea82570476441402186e5000e05dc016908102fa00bc0a5402d804a11e400180d9005a1b9c04d8007042e19941d7876701062b3c724892880bb0174012c05308f20f5412b823b220a001c304819d004a16642118449032100960038479220a0f5412b823b033a182402980030892009430c90348137014c23c83d504ae08ec88280430299014e23c83d504ae08ec882805302060274021856a80a711e40298003000e027405e809b089e006a04dc20b0df6026c2b3866503823eea05ec20b07aa095c11d91050dca001c0a38665038238fc382862c813b014c02ec479000602f2029c47907aa095c0298301220a044c858823b01d21bec0058003000e18240ce805d013a164c23b849a813f1c3404f405388f2441408990b107aa095c11d804301d21bec0058003000e18240ce805d013a014c2c9834308ee1d3489e837e833b03fc02186e501ca42ec10a90ad02ca052a02ec47900061864332805c833709d47ed8449009204120c8d1df092d009e09d802708960804025417b84e210ea06dc44b006205a494e8e5e80df2dd406d403780de17b2012c6fb0016124c08980e9004a0bcc3b3866502f6020a012c0370cca0ebc0124083875e2afa01bc3af006d006e1ea82570476441400d81b10106061e868839282ef040c2b540bd8ce204c204ec09d0dce1bac1d78ad4813b027437f866510da21cc407873702ee05ec05e8cd482f7424c0db83af158d05de15e83af158901761d7805c82e345dc744416d874a318a0b5c80f0fae20fc310837306de13944304169800600c403281691f9a420c15c41698006467c7ed8e46821b0e940c340db87b20194661855b1cae10dc21286db09aa44e4024826f044a0ae42528e09021901c62ce842f00ca156c038836901b6040436d843d009209bc15c82f7093d048e1d28e26821b156c086859e8117022c1ec85a111ea048c0eb416384ba137c03a412381ba048a0b0c1e50752061a0aac7431135054e70383fd10f904b6217812c828b2b7413e8aa0812b286c55d40138026025400083a5113900ee1d8803a8027000c00083af04ae) (ReplayFast.packedGroup 6 0x5540f94015801a1b3400d8009092a066c00686cd0036351c68b84951ac2016c02e8083002a120c03c405b80361b340968031997a199c6b3400199fe0002006c00900b60914006803080e700ac0c280fd0419018e336854c80bf431c677405d8bb214ac677400d8aba003200ac80f0dea301447688eb19de096c29584c90029016e006855d0036129c13140558cb6345a017d0d91a8d0036004800d0f0a00bc12280318636000460e402f801a1e1400d8494805b038c36e400d80120034122802d005e0004042402f80120c6c006402d801200346738c8c801b006c24a80310012006c8458b850e0e01fc25e87410a5200b400681f1097602bc0458db0801b006c37d807f018e00bc25e8fb10b56029c02f83db001900c60048055006209140008c8d02b610d40908c1d19f61b5c36d824502f6323421c86e121161c1c38d845d025631fc7c0805d1ba60f14073405580120c6c018c01b246201fc063847f005e00b42c38494805f14a42998707138900b600d80c71f621bc403f85ab097a23642f483db1066406c837800d9d122f12004c01b001200b4017800d013a16e2006c02d005e1ac4006402f8062002401781250cea150a017c01b001200c401785b8806300b4006803100ca1b1c1a4403180120314016800d0012006c1028074805b0034018859b005a02cc02a402d801200b437d81770012006c91881ff001901560048235058900c6004802d0df605dc00486fb1232003401882c50e9642040788b651c760d6425980ac80630024337802d874a43c2004c0310012003402a858524aa00b202ac00900a60032018c009001a015402d8549186a215c3db8919096e1a7c018405580aa113c02dc00901010156006800902e2014c37080550a9604ec14d808f0a0d0156004800d00a6161402a874b00590156004800d02e2014c2c28055005a1b842ff80b92102057402cc1950bb50156006800900a6161401690811c764212029c7851231009608483a102690026004800d004a1e14358805500e2151c0394009804a014c004815a80a70094029800d02b62d9400f82a480a7014c00680250f0a08140314053801a1e140a04025801a006c0128549180a1ac47104025801a006c3c28c0516f238840298025069219bc6b54053803600343c28c051c42014c0da400d8036016c0068093123216e40928059013b153c052829b0001024e02d800d0126246400d85ad013a061c052c4311a2a1b8409d854f011e0a6c1bb4093801a020602d801b013a16b402cc187005f34542188cff0fd62c4c3308828805b027433785b0801b006c0068007005a0164049808121b201940ee81190276012c2a7802f0dc2052c1c980cb014a069494e904b05ba41a439886c481270164016800d010201941a881a1001a00b400d90d90102057c817810d244e001c0b6886d101e056c09b8009002e01940db8edb081203a420d81cb02fe3a342208682805b00b41148059801a0164006801b00eb18c433790b2805b0034003805b005a03344668075089e056c16e813d07220e4c1ed81a504c2275c1d584c3055e1a043694075805a0034003805b00ea056c00b800901262f944eb853100ca057c09b816d21d221b4264880f09d613a420480e90836072c0bf8e8d08822882049c00d005a01d40ad8009000e024c086816d10d621cc80d87371b7a03da049c3b105e6057c21a8c2f024647ac04984691c0d002600f86e1089a345413a860d08f600248ab40cd801a00b402cc075050e016467f8417098501d61d2800c805b003400d9231019a046409d802d0a9e00bc03a40cd8036373c3738007074a2f74024c5310b56054a006c00d04520332006c05b003601246a380cd119a03d400682dd034a157a07ac05b003601246a3815b17f62dbc2af815f026e408407a40cd8092016c0b34049829a0674066819d029a016c0d1844f119a0b7402481a5809600bc10641a3833a016c00d8c051c42019402581190276153c01784f10196397c94e82be833b016c0ce8b1b0cd201320cec14d045206720d0c74318860bbc056419d80b605c40ad804902be04dc810819d01eb19a451c819f08620a3407a419d971a068c5ae8b81170e2d4c1da836f0b56181c75584c91c690126024866900a905de33a848c82e3016c068414d80b6071a0a0c2ad0cde0122099c3a519c504961d79150823f233421f814f004503de26186691345003602d801b1a8e39c478a8047001a2bac12a814102e100362289197001903ae37788d8813b0a7c58d405b8aba016a00ac0eb01ee0dbc76d801510c1017e2f388a11915016e02d86cd0139016e366805b050e07e402f8cff0746115a02dc01b0d9a016a063cbdd07462682057c98707462efa04ec57d0cde02740a640ab823e0e8409240a5a27641d203fcbf3074626ca02ec56d0791016e05283a3162a19bc6014045879a0dda00dc07f02ee002c30c8045033a006c063813301c9006e0bb819d0036069c01bc4490c11006e0bb819d008a01fc005801b0c1200dc3a584451c7100de03f805c803702bc0bb819d008a01fc00580370036186428d805b0156115202dc2a50c3206843a58561034a1b0c2c7805b06b506962b0874b10b617da0b7c219034902be0ce804500fe05dc00580370036186412b81af06f61c6c39083d5034202bc0d490c502de0a020d4c2770349))) (q (ReplayFast.packedGroup 6 0x4c93488f280271c6c0dc400980020024008c58700150026008800100060024754835d002642c400c87110e2a422c12b802302ca065c0588007800e052a011c70f07260e3c17290cd21aa054200cc0130022002400680010dca02a4306823f035e015a009c0110002000c0048ea906ba003430682090a0e059400c87110296065c845801280331834372827902ae0d9c6399129005202fa009c00701610046000909f0e36422c0058001213e1c54004837b047e3114006860d0dca004473884271cca0aac33e802c8023000484f871500120dec11f8c45001a1834372862f04f639c473283f500590026000801100560044000800d006e00040088023022603a4001801b06ba006402480550012016c1c94009800203fc006810f1f46044c85880030dca006c13c80350326030404f8715079e07ac0d580d50596409c86a904300260022011c0010022008c015c55d0015008e0008003220a0dec0cc8011216231140068019004600ac1c783f5067204bc01f8047027d00ae000801121620064011909f001a09ec0f586b68047006c001910500823114011866f0c99008e0298af280331574008c00100220034001816300a1004600d8001000600942c3801b0002000c012800d002203a4104827b04f2006401183d504ae1e1488e81b102ca11fc105908b01be03741c8818d0e32035c1ed83f5201a118c2ea8097060a3edc7de86b51f3d008e001802523ae148a00cc00d0002082413c801b00060094372869b0e0a1c4484840118036000400182db004900360008003001a42c443d8c81020602f2006c00100060034754802b00160044074801904a600bc011800705e618f408380ff079a04c483a841b008a19d449c404582b2011202dc2e50521008e0178001001a0064129801100563aa4001863d01fe034c0118675032101161d7807c805f003400880010032094c01780ff0c7900be2188003079a41d200cc0110002003403d80190006021a00cc0030b7e10d4022401180320004006802b0021008e33a8ab280233aa4005800303fe00440fc40198002003400c837b04a608fc00182b300450066000800d0056002c025856706f6094c6228003005e188c22f806702ca0062017c00306f602f484f87150dca00ba025c37b04a608fc21a834a80570034000802b000611842ae8086805f18bc868802c80570b6c000400d8002000c00d802b001600bc006804b220a03a402a8049075e00c6249800b1486345c698805b071a00c202dcd6f056a0f7c64a404995e6001c0244055803601541d78d6f1a2e33bc0b58d4680ab2b2c5718af502d62aea025c01b0002000c015804100960ebc068404b8cd22bba006c02f000200ac005800d000616242df8113213e441438d804b02de06e2025c01b0082012c1d78053948635bc68b82b51a8e0cf416381fb1d5d012e5658ae313be2bd45798a9b15da16ac0fd853107c203aa017c0010056002c0068003003618fc017910501d2044c02483af037d00be000802b0036000c01783af036901265658af5012a2bca020ca61075e2de201dc37b035e002c0b98b72805f29843378af0805700040068003005644141ea816904ad00ae080800d8006006c006802580762bcc1d689c4801b000c37280db001a01bc08380bd22d2095c110871b0e2a177436e400d80060dec88280d88013290c64a8d310216049c0c78f868003006c0048001001a00bc2c280410ac200ac10180251ce2183422c826901c100ae017800d0ac2002400d8585000201040128e711a2a3c5430688dd08721164070813700560e440c2829720be0bd2012c001001a00bc2c28025016a0004006802f0b0a12c2012c001001a00bc2c2801b008200242188024808316e42d6402f801a00040294015802a3992012c25106f10036006844f00a90036000800d004a1b3448c86030012012c2fc80ed005e012409b80bb20ea015485e84590722010458440558002003401286cd12320024076801f002e2374011404b8e022f8a024cdd1225500be301816124ce2f8a012c02500021574017404187b6033a017c02f0cc6210a017c1330b6100960068001123200946738e70804b0004046857d1232003437080252132118405581470b0e132429581150b5619fc394809b0252106c0479074804f1b8436d86d70c1e009a011c023026e45947ed40278ca6008a00ac13d22ca4652006c001003616e40068001003616b2006c0010036157425640018012000479f800900020d540068245191a1164161400d802a0004366800d0036009c24a401580120004185800900020d54366800d0036125409d811903ba153c8cf80651cbe00bc723839100e645dc90f818a8003002400a8001001a01042a4801b0d621252020c009002a000400a801b0082018c3184041801a010408c8015000e1bec004801b062e066c8cf804b0b52436402f80e903e21ba429b8e371c0e131c0514041802a006c9184015801a005484c8c1c802b002418d8014805f111c0884015837e4264006c009001a3cfc00a8009005e00061228000805f005400d800d0d9a0154003802f0012016c3758048802b00340048f3f002a00340048cfb0c2232341aa9241048a0c3c020860f00460aec115918f1ba61b6c1c883c501ce03a436683eb06360324929917d00e2067a00ac01b001a1b34004801500b7) (q (ReplayFast.packedGroup 6 0x4c00e801f0ce2009a000c001000f007c332802080030004017800706d600f2000c02f000200a2003c02f000200cc00740018002001c0078003086200342888025129d001e6c380070cd20082000c0210cd2002c0178001007a00aa000c011022e00047548035007600c401c8037007e1272019cea9005100be0168012801700b40058012805b198c0104027806600b200dc02300350076366802680131184004400f804200743348665005e003c00f4033800600ca01fc1fb007d00f6366800e802308a4008402b800e00ba010c001007a00141cb802b00060132003c0070041004e00380128083001c51c403f800e27b201ec00718b900ee0038b528073001c5b74037800e2e3201ac007164500ce0038ab28063001c5ae402f800e2c6a015c0071601009628c845e804300043c0401f804a000c010401b803e006a014c18119fe3454218814f0bf9009e754800f801e0052008c0110e86009a00bc8970c5900161cd83a1000a0ebc00b40058e0e15940024009886a012c08d8107001220a4269852106ed002621a91d30011008e1ce814900090086010802b1809007603b801c803f0e5c0024019803e0064004401f8cc624a200cc6cd003200a453f401980022a4c01780011526008c582801f15d215943dc8b0721322b4400c8ac1239e1624293814513c500661f1849d11320064903402f873a24aa015c0011439007600e8c1680530004638401f805224ac1ce801e8053161458280238002402a00fc0011525004e009836b000600ac582401b8036008c2c38960803700cc00d8029003e257a00dc03312c6006c84c8032805300bc4b180330052006e3c2801a805f00cc2ac802e803725444ab872512a647ac00d803100121bc45fc867708d6143c441403380462582018c07712bd00be01190af12c100a60118ff712c1007e230866b12b1002e017800b0b1e431400f400b801600bc2ff801e80171d2c5b2908109720cb400586a7089e00ca005c00b1efe171c014400b801600c43a580330b922822005c00b00621d2c2c38032801700c400a800b00b24202019cd2f20a500c63a5844f0b8e0472017c02f0ac2007a017c74b05521d2c18a402d800214e2015c39b002d00a63c283490011009e8458014801f091400780010121005e0008ba3002e314c7548b230cd2317200bc0010cca3172002c01f0002001400b88cf17320eb40018a8c802f00240028001005a002400b80050a66009c2d581fd0bd220cc80d846b0cee2fe200bc01700020262013c009000a161c01740178002009c00280090b0e00bc014814f09da0f0c0fe83a3075a2e4c535811f119a005c0188295005500c61ed83e106c62e3a017c00107460eb45d28003152d00a6002802900020e8c1d68b9100062a1a016c3a3075a42645ca8003151500a6002800107460eb433a8667009a000c7548a54804f00242c380050002009c1d18029172627c45d280ef02d600ae84c8b94805300141d685870002000c54489db152e03bc0b58174804f11840044005801200142ac8001000a42bc4ba866b08c225ba002c001003e25b44b4802312ee161c84c897912d600144b7866512e500162d584c90a5600142f388351066203c80d84e9083639c44b88eab12e5001629580270136106c738800512e1009e33b86ad17f225d2011c6fb0011007e3c280098046002200ec6fb0027000405b400d801a11641bc400d8026109c006852121320052009c00d00720d82006c459003e007401c9099001a153c09c8061002641d4825844b004e060c0608014804f136c00f801d02f20aa407387190be61d0c2bb820d01f2461c2eb4013a132004c84c8165089e4654006801f003a030c2a78039002a01a4079869d004e007c00e8ea923a203041ae80b1079e06247f283f318ca01ac014400da1320032014cd010c8e2b0a013c0010a76009c0018afa804f00040a1402580020cea011c0030019008600090dc803714bc2958956803303a40f88e0e802b000417c40138002002c17c400d80020bc2004c00113a1001e0008068800b132437785ab0a5631e42354001800e113c0038001000a002407d80e5230500260008007000a000c00486d70e2a095c11f801520e9002600080051d52001c001800904ae004c38d86cd0016460c321804e8013002400180430019004e0008007000a3aa4001835d0012095c0d7887b00661c84009800b01a602c49268273002a0ddc17080f30d3a009c7e28fd3007a0bb478f4013a132001a006c23f004e2b9a004c0030dca0dec84f823f04a61c5401380a0800b001c000800501f6039409d8021035e1824082800b16e5001600280010006006c3668024800b001c00080030036002485880fb01ca42ec010821f06f618241ae8105007618fc02080890009002600380010006006c84c8024800f0004001800d00121b3400580071d5239c4009870f0e22466c9028f490d89004e00680070c1a000437280091e2a39c4023823f06ce1b340058c731bbe0b448ab802d188a19f2003c00100121b3400580130e1e1c440dc80010006006c00486cd004a42c400986d90dae3d0c074800b0226015438a8257006a059400380308027000400d8003001a0024366802500161b9400980e9021e03fc089821300aa02e42b0817d089214f420581792189004e000800300121b340058c45213e) (ReplayFast.packedGroup 1 0x10006006a000c55d0001000e0008003000a008c2ae80188003002c0038001001201b400a400b800e000400b8040800300b400080050082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38847 : (runProg 6 (evenMask 217) (s38847,get4 s38847 0) p38847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h89 h96 h99 h100 h104 h116 h117 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,Z7839,(R u1 Z4 1)⟩,⟨Z795,Z4949,Z795,Z795⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5404 u117 117),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2506 u104 104),Z6192,(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R Z967 u67 67),Z5086,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5564,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2836,Z6524,Z2836,Z2836⟩⟩,⟨⟨Z470,Z4735,Z470,Z470⟩,⟨Z1114,(R Z5188 u117 117),Z1114,Z1114⟩,⟨Z2185,Z5786,Z2185,Z2185⟩,⟨(R (R Z3118 u116 116) u123 123),(R Z6896 u104 104),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨Z594,Z4824,Z594,Z594⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2336,(R Z5871 u117 117),Z2336,Z2336⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1735 u36 36),Z5423,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2584 u58 58),(R Z6276 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z4171,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z983,Z5112,Z983,Z983⟩,⟨Z1977,(R Z5582 u117 117),Z1977,Z1977⟩,⟨(R Z2874 u117 117),(R Z6680 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z489,Z4759,Z489,Z489⟩,⟨(R u7 Z1146 7),(R Z5218 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2228,(R Z5813 u117 117),Z2228,Z2228⟩,⟨(R u126 Z3209 126),Z7001,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z635,Z4870,Z635,Z635⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5324,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2394 126),Z6020,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z7443,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z901,Z5044,Z901,Z901⟩,⟨Z1758,Z5480,Z1758,Z1758⟩,⟨Z2668,Z6348,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z4383,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5154,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2054,Z5744,Z2054,Z2054⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),Z6761,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4779,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1195,Z5265,Z1195,Z1195⟩,⟨(R u100 Z2270 100),Z5838,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3291 126),(R Z7077 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z679,(R Z4890 u117 117),Z679,Z679⟩,⟨Z1475,(R Z5369 u117 117),Z1475,Z1475⟩,⟨Z2428,Z6068,Z2428,Z2428⟩,⟨Z3505,(R Z7510 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3835,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z917,Z5067,Z917,Z917⟩,⟨Z1871,Z5506,Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z6440,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5171,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2131,(R Z5770 u117 117),Z2131,Z2131⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6855,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4797,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1234 u96 96),Z5286,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2286 100),Z5855,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3328,Z7167,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),Z4916,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1557 32),(R Z5386 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2461,Z6126,Z2461,Z2461⟩,⟨Z3594,(R Z7723 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R Z7851 u116 116),(R u1 Z11 1)⟩,⟨(R (R Z805 u79 79) u96 96),Z4959,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5408 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2521 57),(R Z6216 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨Z1928,(R Z5568 u117 117),Z1928,Z1928⟩,⟨Z2849,(R Z6582 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z477,Z4743,Z477,Z477⟩,⟨(R Z1125 u118 118),Z5192,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2189,Z5796,Z2189,Z2189⟩,⟨(R (R Z3123 u92 92) u116 116),Z6900,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z598 u92 92),Z4856,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1358,(R Z5309 u117 117),Z1358,Z1358⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3388,Z7339,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z868,(R Z5017 u117 117),Z868,Z868⟩,⟨Z1743,Z5429,Z1743,Z1743⟩,⟨(R Z2611 u118 118),Z6292,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4259,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z987 28),Z5139,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),(R Z5713 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6700,Z2878,Z2878⟩⟩,⟨⟨Z493,(R Z4764 u117 117),Z493,Z493⟩,⟨(R u71 Z1161 71),Z5227,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7022 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4875,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u28 Z1409 28),Z5330,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,Z6032,Z2404,Z2404⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z5048,Z905,Z905⟩,⟨(R u100 (R u99 Z1794 99) 100),Z5487,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨Z2675,Z6368,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z363 71),(R Z4405 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1032,Z5158,Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R Z5748 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6789,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z546,Z4783,Z546,Z546⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨Z2274,(R Z5843 u117 117),Z2274,Z2274⟩,⟨(R u126 Z3302 126),(R Z7093 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z685,(R Z4894 u117 117),Z685,Z685⟩,⟨(R Z1496 u89 89),Z5374,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2435,Z6090,Z2435,Z2435⟩,⟨Z3522,(R Z7562 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,Z5072,Z941,Z941⟩,⟨Z1888,Z5540,Z1888,Z1888⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6460,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨Z1079,Z5175,Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z5774,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6879 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4803,Z564,Z564⟩,⟨(R u57 Z1254 57),Z5293,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,(R Z5859 u117 117),Z2295,Z2295⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),Z4932,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,Z5391,Z1590,Z1590⟩,⟨(R (R Z2477 u46 46) u64 64),Z6148,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3609,(R Z7774 u116 116),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4968,Z811,Z811⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5412 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2542 121),Z6236,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4067,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z975 28),(R Z5098 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u54 Z1940 54),(R Z5573 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2857,(R Z6596 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z481,(R Z4747 u117 117),Z481,Z481⟩,⟨Z1129,Z5199,Z1129,Z1129⟩,⟨(R Z2213 u35 35),Z5802,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3195 126),Z6935,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z4861,Z615,Z615⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5316,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u126 Z2380 126),Z5976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,(R Z7368 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,Z5035,Z885,Z885⟩,⟨(R u100 Z1750 100),(R Z5460 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2635,Z6308,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),(R Z4297 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z997,Z5145,Z997,Z997⟩,⟨(R u71 Z2018 71),Z5731,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z6713,Z2884,Z2884⟩⟩,⟨⟨Z517,Z4768,Z517,Z517⟩,⟨(R u71 Z1169 71),Z5234,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,Z5826,Z2248,Z2248⟩,⟨Z3245,Z7031,Z3245,Z3245⟩⟩,⟨⟨Z653,Z4882,Z653,Z653⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5335,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2412,Z6044,Z2412,Z2412⟩,⟨Z3456,Z7464,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3818,Z162,Z162⟩,⟨Z909,(R Z5052 u117 117),Z909,Z909⟩,⟨(R u99 Z1805 99),Z5496,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2684,Z6400,Z2684,Z2684⟩⟩,⟨⟨(R Z386 u104 104),Z4535,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1046,Z5162,Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z5754,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6806,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z550,Z4789,Z550,Z550⟩,⟨Z1215,Z5274,Z1215,Z1215⟩,⟨Z2278,(R Z5847 u117 117),Z2278,Z2278⟩,⟨Z3318,Z7141,Z3318,Z3318⟩⟩,⟨⟨Z699,(R Z4900 u117 117),Z699,Z699⟩,⟨(R u126 Z1535 126),(R Z5378 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2444,Z6102,Z2444,Z2444⟩,⟨Z3546,(R Z7641 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z948,Z5078,Z948,Z948⟩,⟨Z1897,(R Z5547 u117 117),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6480,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z456,(R Z4695 u117 117),Z456,Z456⟩,⟨(R u54 Z1089 54),Z5180,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5778,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z574,Z4808,Z574,Z574⟩,⟨(R u28 Z1302 28),Z5297,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5863 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7261,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4937,Z758,Z758⟩,⟨(R (R Z1600 u79 79) u96 96),Z5396,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2487,Z6160,Z2487,Z2487⟩,⟨Z3615,Z7791,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4973,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5416,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6252,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z4103,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z979 28),Z5107,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5577 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2868,Z6660,Z2868,Z2868⟩⟩,⟨⟨Z485,Z4752,Z485,Z485⟩,⟨(R u7 Z1139 7),Z5205,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2220 99),Z5806,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3202 126),(R Z6980 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z624,Z4865,Z624,Z624⟩,⟨(R u28 Z1398 28),Z5320,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),Z5996,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7435,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z5039,Z894,Z894⟩,⟨(R u100 Z1754 100),(R Z5469 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u99 Z2655 99),Z6334,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z339 7),Z4313,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1017 u92 92),Z5150,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),(R Z5739 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,Z6744,Z2897,Z2897⟩⟩,⟨⟨Z523,Z4775,Z523,Z523⟩,⟨(R u71 Z1175 71),Z5261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,(R Z5832 u117 117),Z2255,Z2255⟩,⟨(R Z3259 u123 123),Z7059,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4886,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5339,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,Z6056,Z2418,Z2418⟩,⟨Z3498,(R Z7482 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3824,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z913,Z5063,Z913,Z913⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5501,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u54 Z2722 54),Z6428,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4571,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1054,Z5167,Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z5759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2959 121),Z6835,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4793,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1227,Z5280,Z1227,Z1227⟩,⟨(R u100 Z2282 100),Z5851,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3323,(R Z7158 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z703,Z4905,Z703,Z703⟩,⟨(R u126 Z1546 126),Z5382,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2452 u79 79),Z6112,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z269,Z3868,Z269,Z269⟩,⟨Z958,Z5082,Z958,Z958⟩,⟨(R Z1919 u69 69),(R Z5555 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2826,Z6500,Z2826,Z2826⟩⟩,⟨⟨Z461,(R Z4709 u117 117),Z461,Z461⟩,⟨Z1107,Z5184,Z1107,Z1107⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z583,Z4812,Z583,Z583⟩,⟨(R (R Z1337 u89 89) u92 92),Z5301,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2325,Z5867,Z2325,Z2325⟩,⟨Z3373,(R Z7283 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z771,Z4945,Z771,Z771⟩,⟨(R Z1605 u79 79),Z5400,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2502 u104 104),Z6176,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3632,Z7812,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7843 u104 104),(R u1 Z5 1)⟩,⟨Z797,Z4950,Z797,Z797⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5405,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2507,Z6200,Z2507,Z2507⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R Z968 u67 67),Z5087,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1924,Z5565,Z1924,Z1924⟩,⟨Z2837,(R Z6528 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨Z1116,(R Z5189 u117 117),Z1116,Z1116⟩,⟨Z2186,Z5793,Z2186,Z2186⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z6897,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z595 u92 92),Z4825,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1346 28),Z5306,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3384,Z7303,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3737,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1739 100),Z5425,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2596,Z6280,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z4179,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z984 28),Z5113,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z5583 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2875 u117 117),(R (R Z6684 u104 104) u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z490,Z4761,Z490,Z490⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2230 99),Z5815,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7003,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z644,(R Z4872 u117 117),Z644,Z644⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5325,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2396,(R Z6024 u116 116),Z2396,Z2396⟩,⟨Z3445,Z7453,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z902,Z5045,Z902,Z902⟩,⟨Z1763,Z5483,Z1763,Z1763⟩,⟨Z2670,Z6352,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z344 7),Z4389,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5155,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z5745,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2928 u104 104) u118 118),Z6764,(R (R Z2928 u104 104) u118 118),(R (R Z2928 u104 104) u118 118)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4780 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u32 Z1197 32),Z5266,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2271,(R Z5839 u117 117),Z2271,Z2271⟩,⟨(R u126 Z3292 126),Z7078,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z680,Z4891,Z680,Z680⟩,⟨Z1476,Z5370,Z1476,Z1476⟩,⟨Z2430,Z6080,Z2430,Z2430⟩,⟨Z3506,(R Z7520 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3837,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z926,(R Z5069 u117 117),Z926,Z926⟩,⟨Z1876,Z5507,Z1876,Z1876⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6444 u116 116),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5172,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6870,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z561,Z4798,Z561,Z561⟩,⟨(R u57 Z1242 57),(R Z5288 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2287,Z5856,Z2287,Z2287⟩,⟨Z3331,Z7169,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z714 7),Z4918,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1560 32),Z5388,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2463,Z6128,Z2463,Z2463⟩,⟨Z3595,(R Z7728 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z4962 u117 117),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6220,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z293,Z3979,Z293,Z293⟩,⟨(R u28 Z972 28),Z5093,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u54 Z1930 54),Z5569,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2850,(R Z6584 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z478,Z4744,Z478,Z478⟩,⟨(R Z1126 u118 118),Z5193,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2196,Z5799,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6913,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z599,Z4857,Z599,Z599⟩,⟨Z1384,Z5310,Z1384,Z1384⟩,⟨Z2346,Z5964,Z2346,Z2346⟩,⟨Z3390,Z7349,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,Z5019,Z877,Z877⟩,⟨Z1744,Z5430,Z1744,Z1744⟩,⟨(R (R Z2612 u116 116) u118 118),Z6296,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z4287,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z988 28),Z5142,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1993 7),Z5723,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2879 54),(R Z6704 u116 116),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z503,Z4765,Z503,Z503⟩,⟨(R u71 Z1163 71),Z5229,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,Z5821,Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z7026,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z4876,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1410 28),Z5332,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2407,Z6034,Z2407,Z2407⟩,⟨Z3452,(R Z7459 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z906,Z5049,Z906,Z906⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z5490 u117 117),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2677,Z6380,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),(R Z4407 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1038,Z5159,Z1038,Z1038⟩,⟨(R u57 Z2089 57),(R Z5749 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z6790,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨Z1205,Z5271,Z1205,Z1205⟩,⟨Z2275,Z5844,Z2275,Z2275⟩,⟨(R u126 Z3304 126),Z7103,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z689,Z4895,Z689,Z689⟩,⟨(R Z1498 u89 89),Z5375,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2438,Z6092,Z2438,Z2438⟩,⟨Z3524,(R Z7586 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,Z5073,Z942,Z942⟩,⟨Z1893,Z5544,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6464,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z450,Z4685,Z450,Z450⟩,⟨(R u54 Z1080 54),Z5176,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5775 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6880,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4804,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1288,(R Z5294 u117 117),Z1288,Z1288⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4933 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,Z5392,Z1592,Z1592⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6150 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3610,(R Z7787 u104 104),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4969,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5413 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z976,Z5099,Z976,Z976⟩,⟨(R u54 Z1943 54),Z5574,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2858,Z6600,Z2858,Z2858⟩⟩,⟨⟨Z482,Z4749,Z482,Z482⟩,⟨(R u7 Z1132 7),Z5200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2216,(R Z5803 u117 117),Z2216,Z2216⟩,⟨(R u126 Z3198 126),Z6937,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,Z4862,Z620,Z620⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5317,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u126 Z2382 126),Z5980,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,Z7384,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z887,Z5036,Z887,Z887⟩,⟨(R u100 Z1751 100),Z5462,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2637 u35 35),Z6316,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4299 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z999,Z5146,Z999,Z999⟩,⟨(R u71 Z2019 71),(R Z5734 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,Z6718,Z2885,Z2885⟩⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,(R Z5828 u117 117),Z2249,Z2249⟩,⟨Z3247,(R Z7032 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z654,Z4883,Z654,Z654⟩,⟨(R u28 Z1414 28),(R Z5336 u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2413,Z6048,Z2413,Z2413⟩,⟨Z3458,Z7465,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3821,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z910,Z5057,Z910,Z910⟩,⟨(R u99 Z1808 99),Z5497,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2689 u36 36),Z6404,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z387,Z4561,Z387,Z387⟩,⟨Z1047,Z5163,Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z5755,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2950 121),Z6807,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z551,Z4790,Z551,Z551⟩,⟨Z1220,Z5275,Z1220,Z1220⟩,⟨(R u100 Z2279 100),(R Z5848 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,(R Z7143 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z700,Z4901,Z700,Z700⟩,⟨(R u126 Z1536 126),Z5379,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u79 79),Z6104,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3547,Z7642,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z259,Z3863,Z259,Z259⟩,⟨Z950,Z5079,Z950,Z950⟩,⟨Z1898,Z5548,Z1898,Z1898⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6484,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z458,Z4699,Z458,Z458⟩,⟨Z1103,Z5181,Z1103,Z1103⟩,⟨Z2163,(R Z5779 u117 117),Z2163,Z2163⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z576,(R Z4809 u117 117),Z576,Z576⟩,⟨(R (R Z1313 u30 30) u58 58),Z5298,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5864 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7262,Z3357,Z3357⟩⟩,⟨⟨(R u32 Z761 32),Z4938,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5397,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2490,Z6166,Z2490,Z2490⟩,⟨Z3618,(R Z7792 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4975 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u54 Z2572 54),Z6260,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4107 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z980,Z5109,Z980,Z980⟩,⟨(R (R Z1974 u104 104) u118 118),Z5578,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2869,Z6664,Z2869,Z2869⟩⟩,⟨⟨Z486,Z4753,Z486,Z486⟩,⟨(R u7 Z1141 7),Z5206,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,Z5809,Z2222,Z2222⟩,⟨(R u126 Z3203 126),Z6988,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z625,Z4866,Z625,Z625⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5321,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z7439 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z5041,Z895,Z895⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u99 Z2658 99),Z6338,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z340 7),Z4351,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5151,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨Z2913,Z6749,Z2913,Z2913⟩⟩,⟨⟨Z529,Z4776,Z529,Z529⟩,⟨Z1182,Z5262,Z1182,Z1182⟩,⟨Z2258,(R Z5834 u117 117),Z2258,Z2258⟩,⟨(R Z3260 u123 123),Z7064,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4887,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5365,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2425,Z6058,Z2425,Z2425⟩,⟨Z3500,(R Z7484 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3825,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z914,Z5064,Z914,Z914⟩,⟨(R u100 (R u99 Z1853 99) 100),(R Z5503 u117 117),(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R u54 Z2723 54),(R Z6430 u104 104),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4575 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1070 u69 69),(R Z5168 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2125 121),Z5766,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2961 121),(R Z6837 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,Z4794,Z555,Z555⟩,⟨(R Z1229 u96 96),(R Z5281 u117 117),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2283 100),Z5852,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3324,Z7159,Z3324,Z3324⟩⟩,⟨⟨Z704,Z4906,Z704,Z704⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨(R Z2453 u79 79),Z6118,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3589,Z7701,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z961,Z5083,Z961,Z961⟩,⟨(R (R Z1920 u69 69) u117 117),Z5559,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2827,Z6512,Z2827,Z2827⟩⟩,⟨⟨Z465,(R Z4711 u117 117),Z465,Z465⟩,⟨Z1108,Z5185,Z1108,Z1108⟩,⟨Z2175,(R Z5783 u117 117),Z2175,Z2175⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨Z585,Z4816,Z585,Z585⟩,⟨(R (R Z1338 u89 89) u92 92),Z5302,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨Z2328,Z5868,Z2328,Z2328⟩,⟨Z3375,Z7287,Z3375,Z3375⟩⟩,⟨⟨(R u32 Z774 32),Z4946,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5401,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2503,Z6180,Z2503,Z2503⟩,⟨Z3661,(R Z7833 u104 104),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z7845 u104 104),(R u1 Z6 1)⟩,⟨Z799,Z4952,Z799,Z799⟩,⟨Z1659,Z5406,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z3884,Z289,Z289⟩,⟨(R Z969 u67 67),Z5088,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1925,Z5566,Z1925,Z1925⟩,⟨Z2839,Z6532,Z2839,Z2839⟩⟩,⟨⟨Z473,Z4741,Z473,Z473⟩,⟨Z1119,Z5190,Z1119,Z1119⟩,⟨Z2187,Z5794,Z2187,Z2187⟩,⟨(R (R Z3120 u92 92) u123 123),Z6898,(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R Z596 u92 92),Z4852,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1347 28),(R Z5307 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3385,Z7316,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R Z859 u89 89),Z5014,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1740 100),(R Z5427 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6284,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4221,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z985 28),Z5114,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),Z5585,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2876,(R Z6688 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z491,Z4762,Z491,Z491⟩,⟨(R u7 Z1149 7),Z5221,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2233 99),Z5816,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3211,Z7005,Z3211,Z3211⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4873,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5326,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2401,Z6028,Z2401,Z2401⟩,⟨Z3446,(R Z7456 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,Z5046,Z903,Z903⟩,⟨(R u100 (R u99 Z1792 99) 100),(R Z5484 u117 117),(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨Z2671,Z6356,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1023,Z5156,Z1023,Z1023⟩,⟨(R Z2056 u36 36),Z5746,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u118 118),Z6775,(R (R (R Z2930 u104 104) u116 116) u118 118),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4781,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1198,Z5267,Z1198,Z1198⟩,⟨Z2272,Z5840,Z2272,Z2272⟩,⟨(R u126 Z3293 126),Z7079,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z681,Z4892,Z681,Z681⟩,⟨Z1487,Z5371,Z1487,Z1487⟩,⟨Z2432,(R Z6082 u104 104),Z2432,Z2432⟩,⟨Z3519,Z7521,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3840,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z938,Z5070,Z938,Z938⟩,⟨Z1879,Z5508,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6448,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4675,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1076,Z5173,Z1076,Z1076⟩,⟨Z2145,Z5772,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u28 Z562 28),Z4799,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2288 100),(R Z5857 u117 117),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3333,Z7173,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4919,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z5389,Z1566,Z1566⟩,⟨Z2472,Z6134,Z2472,Z2472⟩,⟨Z3596,Z7729,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z4964,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6224,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4031,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z973,Z5095,Z973,Z973⟩,⟨Z1931,Z5571,Z1931,Z1931⟩,⟨Z2851,Z6588,Z2851,Z2851⟩⟩,⟨⟨Z479,Z4745,Z479,Z479⟩,⟨(R Z1127 u118 118),Z5194,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2210 u35 35),Z5800,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6923,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,Z4859,Z606,Z606⟩,⟨(R (R Z1388 u89 89) u92 92),Z5312,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨Z3412,Z7362,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,(R Z5025 u117 117),Z879,Z879⟩,⟨Z1746,Z5456,Z1746,Z1746⟩,⟨Z2613,Z6300,Z2613,Z2613⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4291,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z989,Z5143,Z989,Z989⟩,⟨(R u7 Z1997 7),(R Z5728 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u54 Z2881 54),Z6708,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z514,Z4766,Z514,Z514⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,Z5823,Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7027 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4877,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5333,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2409,Z6036,Z2409,Z2409⟩,⟨Z3454,Z7460,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z5050,Z907,Z907⟩,⟨(R u100 (R u99 Z1797 99) 100),Z5492,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2679,(R Z6384 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z366 71),Z4411,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1041,Z5160,Z1041,Z1041⟩,⟨(R u57 Z2095 57),Z5750,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6793,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z548,Z4785,Z548,Z548⟩,⟨Z1209,Z5272,Z1209,Z1209⟩,⟨(R u100 Z2276 100),Z5845,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3315 u96 96),Z7119,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z692,(R Z4898 u117 117),Z692,Z692⟩,⟨(R Z1499 u89 89),Z5376,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2439,(R Z6096 u116 116),Z2439,Z2439⟩,⟨Z3525,Z7604,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5074,Z943,Z943⟩,⟨Z1894,Z5545,Z1894,Z1894⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6472,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z452,Z4687,Z452,Z452⟩,⟨Z1082,Z5178,Z1082,Z1082⟩,⟨(R Z2160 u58 58),Z5776,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z566 28),Z4806,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1290 28),Z5295,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5861,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7199,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,(R Z5393 u117 117),Z1594,Z1594⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6152 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3611,(R (R Z7789 u104 104) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4971,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5414 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4093,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z977,Z5100,Z977,Z977⟩,⟨Z1957,Z5575,Z1957,Z1957⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨Z483,Z4750,Z483,Z483⟩,⟨(R u7 Z1135 7),Z5202,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2217 99),Z5804,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3199 126),Z6942,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,Z4863,Z621,Z621⟩,⟨(R (R Z1393 u89 89) u123 123),Z5318,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u126 Z2384 126),Z5984,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3424,(R Z7388 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z891,Z5037,Z891,Z891⟩,⟨(R u100 Z1752 100),Z5463,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u99 Z2651 99),Z6328,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z337 7),Z4303,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1002,Z5147,Z1002,Z1002⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5736,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2888,Z6731,Z2888,Z2888⟩⟩,⟨⟨Z519,Z4773,Z519,Z519⟩,⟨(R u71 Z1172 71),Z5259,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,Z5829,Z2252,Z2252⟩,⟨Z3257,Z7038,Z3257,Z3257⟩⟩,⟨⟨Z657,Z4884,Z657,Z657⟩,⟨Z1447,Z5337,Z1447,Z1447⟩,⟨Z2415,Z6050,Z2415,Z2415⟩,⟨Z3488,(R Z7479 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3822,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z911,Z5058,Z911,Z911⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5499 u117 117),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2691 u36 36),Z6408,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z4563,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1049,Z5164,Z1049,Z1049⟩,⟨(R u121 Z2119 121),(R Z5757 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R Z6816 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4791,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1221,Z5277,Z1221,Z1221⟩,⟨Z2280,(R Z5849 u117 117),Z2280,Z2280⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨Z701,Z4902,Z701,Z701⟩,⟨(R u126 Z1544 126),Z5380,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2450 u79 79),Z6108,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3550,(R Z7658 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z952,Z5080,Z952,Z952⟩,⟨Z1899,Z5551,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6488 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z459,Z4703,Z459,Z459⟩,⟨Z1104,Z5182,Z1104,Z1104⟩,⟨Z2164,Z5780,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z577,Z4810,Z577,Z577⟩,⟨Z1331,(R Z5299 u117 117),Z1331,Z1331⟩,⟨(R Z2321 u61 61),(R Z5865 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,(R Z7263 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z768 32),Z4942,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5398,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2493,Z6168,Z2493,Z2493⟩,⟨Z3619,Z7795,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4976,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z5420,Z1720,Z1720⟩,⟨Z2576,Z6264,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z311 7),Z4111,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u28 Z981 28),Z5110,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1975 u118 118),Z5580,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2872 u117 117),(R Z6668 u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z487,Z4757,Z487,Z487⟩,⟨(R u7 Z1143 7),Z5211,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2224 99),Z5810,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3205 126),(R Z6990 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z631,Z4868,Z631,Z631⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5322,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2391 126),(R Z6012 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7440,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨Z1756,(R Z5477 u117 117),Z1756,Z1756⟩,⟨(R (R Z2661 u116 116) u123 123),Z6340,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4359,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1019 u116 116),Z5152,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z2052 u36 36),Z5741,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u118 118),Z6755,(R (R (R Z2925 u104 104) u116 116) u118 118),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z535,Z4777,Z535,Z535⟩,⟨(R u32 Z1193 32),Z5263,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2261,Z5836,Z2261,Z2261⟩,⟨Z3261,Z7071,Z3261,Z3261⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4888,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5366,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2426,Z6060,Z2426,Z2426⟩,⟨Z3501,(R Z7488 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3830,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z915,Z5065,Z915,Z915⟩,⟨(R u100 Z1859 100),(R Z5504 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u54 Z2729 54),(R Z6432 u104 104),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z418 65),Z4579,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5169,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z6838,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4795 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1230 u96 96),Z5283,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2284,(R Z5853 u117 117),Z2284,Z2284⟩,⟨Z3325,(R Z7163 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z4914,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1554 32),Z5384,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3591,Z7704,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z272,Z3880,Z272,Z272⟩,⟨(R Z964 u67 67),(R Z5084 u117 117),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5562 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2828,(R Z6516 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z467,(R Z4719 u117 117),Z467,Z467⟩,⟨Z1110,Z5186,Z1110,Z1110⟩,⟨Z2177,(R Z5784 u117 117),Z2177,Z2177⟩,⟨(R u28 Z3091 28),Z6893,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z590,Z4818,Z590,Z590⟩,⟨(R Z1339 u89 89),(R Z5303 u117 117),(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨Z2332,(R Z5869 u117 117),Z2332,Z2332⟩,⟨Z3378,Z7289,Z3378,Z3378⟩⟩,⟨⟨(R u32 Z777 32),Z4947,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5402,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2504 u104 104),Z6184,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3663,Z7837,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7850,(R u1 Z7 1)⟩,⟨Z802,Z4955,Z802,Z802⟩,⟨(R u1 Z1666 1),Z5407,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),(R Z6214 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨Z970,Z5091,Z970,Z970⟩,⟨(R u54 Z1927 54),Z5567,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2848,Z6580,Z2848,Z2848⟩⟩,⟨⟨Z476,Z4742,Z476,Z476⟩,⟨(R Z1124 u118 118),Z5191,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2188,Z5795,Z2188,Z2188⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),(R Z6899 u116 116),(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R Z597 u92 92),Z4853,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1349 28),(R Z5308 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5015,Z864,Z864⟩,⟨(R u100 Z1741 100),Z5428,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6288 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z4235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z986,Z5138,Z986,Z986⟩,⟨(R u7 Z1987 7),Z5586,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u117 117),Z6690,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z492,Z4763,Z492,Z492⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u123 123),(R Z5819 u117 117),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3231,(R Z7007 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4874,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1408 28),Z5329,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2402,Z6030,Z2402,Z2402⟩,⟨Z3447,Z7457,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,(R Z5047 u117 117),Z904,Z904⟩,⟨(R u100 (R u99 Z1793 99) 100),Z5486,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨Z2673,Z6360,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z362 71),Z4403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1025,Z5157,Z1025,Z1025⟩,⟨Z2083,(R Z5747 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z6784,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4782,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u32 Z1200 32),Z5268,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2273 100),Z5841,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3301 126),Z7084,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z683,Z4893,Z683,Z683⟩,⟨(R Z1495 u89 89),Z5373,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2433,(R Z6084 u104 104),Z2433,Z2433⟩,⟨Z3521,(R Z7537 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3841,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z940,Z5071,Z940,Z940⟩,⟨Z1885,Z5534,Z1885,Z1885⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6452,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4679 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1077,(R Z5174 u117 117),Z1077,Z1077⟩,⟨Z2151,Z5773,Z2151,Z2151⟩,⟨(R u57 Z3019 57),Z6878,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4802,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1253 57),Z5292,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2291,(R Z5858 u117 117),Z2291,Z2291⟩,⟨Z3337,Z7184,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5390,Z1579,Z1579⟩,⟨(R (R Z2475 u46 46) u64 64),Z6136,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3606,(R Z7732 u116 116),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z4965,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1695 65),Z5411,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6232,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4059,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z974,Z5096,Z974,Z974⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2856,Z6592,Z2856,Z2856⟩⟩,⟨⟨Z480,Z4746,Z480,Z480⟩,⟨(R Z1128 u118 118),Z5197,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2212,Z5801,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6928,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z4860,Z609,Z609⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5313,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u126 Z2377 126),Z5972,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z7366,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5029,Z882,Z882⟩,⟨(R u100 Z1749 100),Z5459,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2620,Z6304,Z2620,Z2620⟩⟩,⟨⟨Z334,Z4295,Z334,Z334⟩,⟨(R u28 Z990 28),(R Z5144 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5730,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u54 Z2882 54),(R Z6712 u116 116),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z515,Z4767,Z515,Z515⟩,⟨(R u71 Z1167 71),Z5233,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,(R Z5824 u117 117),Z2246,Z2246⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7030 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,Z4881,Z652,Z652⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5334,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2411,Z6040,Z2411,Z2411⟩,⟨Z3455,(R Z7463 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z141,Z141⟩,⟨Z908,(R Z5051 u117 117),Z908,Z908⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z5495 u117 117),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2681,Z6392,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z368 71),Z4415,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1044,(R Z5161 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z5752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z6804 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4788,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1212,(R Z5273 u117 117),Z1212,Z1212⟩,⟨(R u100 Z2277 100),Z5846,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4899 u117 117),Z696,Z696⟩,⟨(R u126 Z1533 126),Z5377,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2441,Z6100,Z2441,Z2441⟩,⟨Z3545,(R Z7628 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,Z5077,Z945,Z945⟩,⟨Z1895,Z5546,Z1895,Z1895⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6476 u104 104),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z453,Z4691,Z453,Z453⟩,⟨Z1088,(R Z5179 u117 117),Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),Z5777,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,Z4807,Z573,Z573⟩,⟨(R u28 Z1291 28),Z5296,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5862,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7260 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z4936,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,Z5395,Z1597,Z1597⟩,⟨Z2484,Z6158,Z2484,Z2484⟩,⟨Z3613,(R Z7790 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4972,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5415,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6248,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4099,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z978 28),Z5101,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5576,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2860,(R Z6656 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z484,Z4751,Z484,Z484⟩,⟨(R u7 Z1137 7),(R Z5204 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2219,Z5805,Z2219,Z2219⟩,⟨(R u126 Z3200 126),(R Z6957 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z623,(R Z4864 u117 117),Z623,Z623⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5319,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2386 126),Z5988,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z7392,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z892,(R Z5038 u117 117),Z892,Z892⟩,⟨(R u100 Z1753 100),Z5466,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2652,(R Z6332 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4311,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1008,Z5148,Z1008,Z1008⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5738,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u54 Z2890 54),Z6734,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨(R u71 Z1174 71),Z5260,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z5831,Z2254,Z2254⟩,⟨(R Z3258 u123 123),Z7049,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z663,(R Z4885 u117 117),Z663,Z663⟩,⟨Z1461,Z5338,Z1461,Z1461⟩,⟨Z2417,Z6052,Z2417,Z2417⟩,⟨Z3491,(R (R Z7481 u104 104) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3823,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z912,Z5062,Z912,Z912⟩,⟨(R u100 (R u99 Z1846 99) 100),Z5500,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R Z2692 u36 36),Z6416,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u1 Z392 1),Z4567,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1051,Z5166,Z1051,Z1051⟩,⟨(R u121 Z2121 121),Z5758,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2958 121),Z6830,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,Z4792,Z553,Z553⟩,⟨Z1224,Z5279,Z1224,Z1224⟩,⟨Z2281,Z5850,Z2281,Z2281⟩,⟨Z3322,Z7148,Z3322,Z3322⟩⟩,⟨⟨Z702,Z4903,Z702,Z702⟩,⟨(R u126 Z1545 126),Z5381,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2451 u79 79),Z6110,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3564,(R Z7683 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z954,Z5081,Z954,Z954⟩,⟨Z1902,Z5553,Z1902,Z1902⟩,⟨Z2825,Z6492,Z2825,Z2825⟩⟩,⟨⟨Z460,Z4707,Z460,Z460⟩,⟨Z1105,(R Z5183 u117 117),Z1105,Z1105⟩,⟨Z2166,Z5781,Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z579,Z4811,Z579,Z579⟩,⟨(R (R Z1336 u89 89) u92 92),Z5300,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨Z2323,Z5866,Z2323,Z2323⟩,⟨Z3372,Z7264,Z3372,Z3372⟩⟩,⟨⟨(R u32 Z770 32),Z4944,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5399 u117 117),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2501 u104 104),Z6172,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3620,(R Z7809 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5421,Z1729,Z1729⟩,⟨(R u54 Z2579 54),Z6272,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,(R Z5111 u117 117),Z982,Z982⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5581 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2873 u117 117),Z6672,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z488,Z4758,Z488,Z488⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2226 99),(R Z5812 u117 117),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3206 126),Z6991,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,Z4869,Z632,Z632⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5323 u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2393 126),Z6016,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,(R Z7442 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z5043 u117 117),Z899,Z899⟩,⟨Z1757,Z5479,Z1757,Z1757⟩,⟨Z2667,(R Z6344 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z4377,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5153 u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2053 u36 36),(R Z5743 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2926 u116 116) u118 118),Z6760,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4778,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1194,(R Z5264 u117 117),Z1194,Z1194⟩,⟨Z2269,Z5837,Z2269,Z2269⟩,⟨(R Z3263 u123 123),Z7073,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4889,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5367,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2427,Z6066,Z2427,Z2427⟩,⟨Z3503,(R Z7499 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3833,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z916,Z5066,Z916,Z916⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z5505 u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2735,Z6436,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z4603,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5170,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6852,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 Z558 28),Z4796,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1233 u96 96),Z5284,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u100 Z2285 100),Z5854,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3326,(R Z7164 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4915,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1556 32),Z5385,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2459,Z6124,Z2459,Z2459⟩,⟨Z3593,Z7719,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z286,Z3881,Z286,Z286⟩,⟨(R Z966 u67 67),Z5085,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5563,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2830,Z6520,Z2830,Z2830⟩⟩,⟨⟨Z469,Z4733,Z469,Z469⟩,⟨Z1113,(R Z5187 u117 117),Z1113,Z1113⟩,⟨Z2183,(R Z5785 u117 117),Z2183,Z2183⟩,⟨(R (R Z3092 u58 58) u64 64),Z6895,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),Z4820,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1340 u92 92),Z5304,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2334,(R Z5870 u117 117),Z2334,Z2334⟩,⟨Z3380,Z7296,Z3380,Z3380⟩⟩,⟨⟨(R u32 Z778 32),(R Z4948 u117 117),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1614 32),Z5403,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2505 u104 104),Z6188,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3666,(R Z7838 u116 116),Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38847 ok38847)
