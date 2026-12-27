import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s31880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965375156276) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 9371972912422530613306) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 1130522263792844822) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584161895) (lf 675621314945531924) (lf 7584161895) (lf 7584161895))) (node (node (lf 80999653353768227677749252) (lf 837755298638151708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 131948912394304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 138000118644778) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007269) (lf 8191327228716233981974) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 9371783753541599313964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 9150611997831264501844) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 5534689829625983565832) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211543) (lf 999889284209819684) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 963869282344288308) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227823600260169882) (lf 1130491476527284232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510263619740) (lf 7969876220142187741192) (lf 121510263619740) (lf 121510263619740)) (lf 3359063))) (node (node (node (lf 1597579) (lf 9328869440) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 1080973869248479296) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1130493677161185312) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 7969714097152671875092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385041) (lf 900805693824106524) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 109958277054536) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712335) (lf 1103503966845255736) (lf 1712335) (lf 1712335)) (node (lf 2056381) (lf 882790196339834906) (lf 2056381) (lf 2056381))) (node (node (lf 954862087049461892) (lf 963864884700430380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387139475112755220) (lf 9372062999808240975958) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110882003) (lf 6493929528659879837704) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326241) (lf 7453367402570055188518) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638221) (lf 9372062981116543303732) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 1130534357481406472) (lf 140200551866543) (lf 140200551866543)) (node (lf 122609909481630) (lf 6272559594774731063308) (lf 122609909481630) (lf 122609909481630)) (lf 3391845))) (node (node (node (lf 11074084997) (lf 117657073090646) (lf 11074084997) (lf 11074084997)) (node (lf 126455515504802) (lf 1117009263874179136) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399305) (lf 1130500274499485732) (lf 14027399305) (lf 14027399305)) (node (lf 1144046262788145326) (lf 7969822183543728963604) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 2214731789) (lf 85768350154780) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 9372062992111659581512) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 1130514570298343492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040497) (lf 828750299346173984) (lf 1040497) (lf 1040497))) (node (node (lf 5972959255) (lf 9150666019036560490540) (lf 5972959255) (lf 5972959255)) (node (lf 12819308695) (lf 1144046255204073562) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348809) (lf 720650714149552136) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473717) (lf 7674701319752812838968) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 900822186498523194) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 1130517865075179532) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 6789095450437302304780) (lf 7181475939) (lf 7181475939)) (lf 3359091))) (node (node (node (lf 9664798852) (lf 7822194192156302082076) (lf 9664798852) (lf 9664798852)) (node (lf 7046733833) (lf 139646433181760) (lf 7046733833) (lf 7046733833)) (node (lf 99740291233317385788735498) (lf 1130504672680280102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 7010483406417541988374) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 1116978477548781596) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 1144026463994724428) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 1103512765085892696) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7969741127546529169444) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 1116991671687970868) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120705081) (lf 1144050653250650208) (lf 8120705081) (lf 8120705081)) (node (lf 136903762043093) (lf 747672311913824264) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195211) (lf 8191291225207982391364) (lf 3195211) (lf 3195211))) (node (node (lf 4362346525) (lf 963872581281824826) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311491) (lf 1130514567077117972) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370116) (lf 7969759128750899150860) (lf 134155788370116) (lf 134155788370116)) (lf 85771235622940)))) (node (node (node (node (lf 155659) (lf 102263910039610) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1080966172667363386) (lf 11476983971) (lf 11476983971)) (node (lf 15503843529) (lf 1130491477735243802) (lf 15503843529) (lf 15503843529)) (node (lf 7584161893) (lf 6789095454835348815892) (lf 7584161893) (lf 7584161893))) (node (node (lf 112709673787525) (lf 9371783744745506291740) (lf 112709673787525) (lf 112709673787525)) (node (lf 837765199679471754) (lf 1144046255204073536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 936861435992506508) (lf 1130507971886301232) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 6789122479731647971354) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704687637) (lf 94564442964012) (lf 5704687637) (lf 5704687637)) (node (lf 12148170899) (lf 117654187360342) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 6124985639985762959368) (lf 121510599237781) (lf 121510599237781)) (node (lf 3408153) (lf 7969786164642314584102) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635348) (lf 1035926877187555380) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685058221) (lf 1130500272620437512) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 909801898499457032) (lf 69825498701911) (lf 69825498701911)) (lf 3391835))) (node (node (node (lf 873787397950750852) (lf 136348770959424) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565637) (lf 963882476215304256) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1103483074513403936) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324303) (lf 6493992585651732906004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 918820093004709916) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 1035937872303882312) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 1130534360702631992) (lf 14966972619) (lf 14966972619)) (node (lf 137455329837244) (lf 6125057710773940551712) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 5838659603) (lf 94565114265644) (lf 5838659603) (lf 5838659603)) (node (lf 103916265447573) (lf 131948912312410) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 675614717875765256) (lf 122610110881943) (lf 122610110881943)) (node (lf 3408169) (lf 999890383721447462) (lf 3408169) (lf 3408169))) (node (node (lf 8117288054694580748428) (lf 963872580610555962) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1144019321196232862) (lf 1130488178260787212) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144036915261587614) (lf 7231790286609372577804) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 139647305891930) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 1026938369496236096) (lf 7046750245) (lf 7046750245)) (node (lf 119310502109321) (lf 1130514568150859812) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856913457) (lf 7674728321559367811092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 1026906483659112476) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 963882476886474828) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461164236816) (lf 1130534361507938372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 991329) (lf 882793494874718240) (lf 991329) (lf 991329))) (node (node (lf 2214764553) (lf 837768493851426868) (lf 2214764553) (lf 2214764553)) (node (lf 12819161239) (lf 1080989262411497568) (lf 12819161239) (lf 12819161239)) (node (lf 5973401673) (lf 6789140484234552836104) (lf 5973401673) (lf 5973401673)) (node (lf 3440955) (lf 8191291218610912624696) (lf 3440955) (lf 3440955))) (node (node (lf 10805829787) (lf 918836584605384762) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1130534357749841932) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 6272613637970259607564) (lf 15369789603) (lf 15369789603)) (lf 3539315))) (node (node (node (lf 13422952585) (lf 9371720694350722990108) (lf 13422952585) (lf 13422952585)) (node (lf 7046897673) (lf 131948912312384) (lf 7046897673) (lf 7046897673)) (node (lf 113263322349706) (lf 1130522264866586662) (lf 113263322349706) (lf 113263322349706)) (node (lf 1666396739890462770) (lf 738672809240461334) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 7822230229749414133804) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 963886874932985940) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 138004682096744) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 765702103586127908) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 900818887963639860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 1144039658134257764) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311374647496) (lf 6789194527430081380360) (lf 119311374647496) (lf 119311374647496)) (node (lf 3457357) (lf 999906876395864132) (lf 3457357) (lf 3457357))) (node (node (lf 6510092321) (lf 102261695660090) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 1130534358286712852) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 828739304229896204) (lf 1892455) (lf 1892455)) (lf 1026906486276390940)))) (node (node (node (node (lf 548899) (lf 102263910301754) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 918844280247222336) (lf 15235113123) (lf 15235113123)) (node (lf 117661570236610) (lf 1130500273828397082) (lf 117661570236610) (lf 117661570236610)) (node (lf 7584161865) (lf 6125039689778361270292) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 85767947288604) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 9150503904843137646664) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1130522265537675312) (lf 1695823) (lf 1695823)) (node (lf 8121032793) (lf 720660609754202138) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 1144008871808335916) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1026938369496318038) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406036) (lf 7453151213295266594824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195163) (lf 7231952430489609371686) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682651) (lf 98963160825908) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956091) (lf 1103489669972656136) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 972852293282758664) (lf 69825364451407) (lf 69825364451407)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 112159514902604) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 1117004865827602496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321028) (lf 1130514567882424352) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 110621361574202983892762670) (lf 6494001592850987663380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 8486457122796149047324) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 1144024264971386952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 1130517868430622782) (lf 16040845519) (lf 16040845519)) (node (lf 8523604031) (lf 6494001599448057430048) (lf 8523604031) (lf 8523604031))) (node (node (lf 14429708439) (lf 1080958476085887020) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 1144039658134208602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 693629116385280008) (lf 14430134423) (lf 14430134423)) (node (lf 3309867) (lf 828755796904312874) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615890572) (lf 1035930175722225722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35737953509409) (lf 1130494775330652172) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338129) (lf 8191020978444014092300) (lf 6510338129) (lf 6510338129)) (lf 3391851))) (node (node (node (lf 73735) (lf 139646433230855) (lf 73735) (lf 73735)) (node (lf 3825524745) (lf 1117010363385823296) (lf 3825524745) (lf 3825524745)) (node (lf 50033081294923) (lf 1130522264732368932) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507191877809) (lf 7969930269934786052116) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 1116978477548699676) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1035940071327088716) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 134703731245130) (lf 114912724066449) (lf 114912724066449)) (node (lf 794689) (lf 7969930276531855818784) (lf 794689) (lf 794689))) (node (node (lf 5972860937) (lf 918833285130879028) (lf 5972860937) (lf 5972860937)) (node (lf 104465954029718) (lf 1080990361923141728) (lf 104465954029718) (lf 104465954029718)) (node (lf 6510288981) (lf 738665112659066888) (lf 6510288981) (lf 6510288981)) (node (lf 3277119) (lf 999900279326097464) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 9150503897146556252218) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1103472078591655956) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 7969714092754625363980) (lf 1876069) (lf 1876069)) (lf 3539321))) (node (node (node (lf 352267) (lf 8486313007608072929308) (lf 352267) (lf 352267)) (node (lf 58827831894059) (lf 125351439925312) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1130500274902138922) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 792716004769005590) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 9150395803058917769260) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1080980466318393428) (lf 132503030833297) (lf 132503030833297)) (node (lf 963886882651390098) (lf 6051162634893771505672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293453) (lf 7969822192339821985828) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 8412634130898297126964) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 1144040757645885542) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 792708308187611144) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260753) (lf 999913473465630800) (lf 3260753) (lf 3260753))) (node (node (lf 10805821596) (lf 1026922976333529146) (lf 10805821596) (lf 10805821596)) (node (lf 117111747289221) (lf 1130494776001740822) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 5903633724897170210836) (lf 16040911075) (lf 16040911075)) (lf 94567328645164)))) (node (node (node (node (lf 1335429) (lf 109960491499584) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 109957605818432) (lf 6778363941) (lf 6778363941)) (node (lf 126458200178882) (lf 1130517866014703642) (lf 126458200178882) (lf 126458200178882)) (node (lf 1630363545429098538) (lf 7010483405318030360596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7526974222789667537028) (lf 85769021030428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 963880277863219272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 1130507972423172152) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 792718203792261146) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117110136283269) (lf 9150503889449974857772) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112869924) (lf 1117010363385905238) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 666607518621007880) (lf 1761367) (lf 1761367)) (node (lf 3490077) (lf 8191183122324250886182) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 9150611980239078457396) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732696719070832476190) (lf 1130522262853320712) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 105785658223678075989245982) (lf 5682263784414951669772) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408225))) (node (node (node (lf 4630683653) (lf 116557561462868) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 116554675683392) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 137999447556128) (lf 14027399365) (lf 14027399365)) (node (lf 140203907735759) (lf 7674611227969055965204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 9371900838335818137628) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 9150620998433449492552) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 134702925938750) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204511707326) (lf 792721502327144480) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 3825393685) (lf 8855473077860397006892) (lf 3825393685) (lf 3825393685)) (node (lf 12819308723) (lf 1144040757645852762) (lf 12819308723) (lf 12819308723)) (node (lf 53332287348821) (lf 6789122469836043321352) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309873) (lf 7969930285327948841008) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 1144016568389730362) (lf 4228128799) (lf 4228128799)) (node (lf 1614019) (lf 1130504670935449612) (lf 1614019) (lf 1614019)) (node (lf 6510288929) (lf 7453160222693544607756) (lf 6510288929) (lf 6510288929)) (lf 3285391))) (node (node (node (lf 139273) (lf 1144050654123114616) (lf 139273) (lf 139273)) (node (lf 3288637449) (lf 126450683035712) (lf 3288637449) (lf 3288637449)) (node (lf 58829979607107) (lf 1130534359360454692) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507124760752) (lf 7010456384819777716246) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940557) (lf 8855473069064303984668) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1144026463994642508) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 134704133898320) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 999887085186564128) (lf 3227907) (lf 3227907))) (node (node (lf 5973155873) (lf 98962489475124) (lf 5973155873) (lf 5973155873)) (node (lf 4362543157) (lf 136347495776352) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 7453232278088559411208) (lf 6510288969) (lf 6510288969)) (node (lf 3408201) (lf 999903577860980798) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 8855392020763685584954) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 1130500273425743892) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134550210374361710628) (lf 6494001588452941152268) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3383707))) (node (node (node (lf 1400971) (lf 9371756723147742019612) (lf 1400971) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 126450951569472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920055308) (lf 1130514568553513002) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859763) (lf 8191210135125922136086) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 837764094731173932) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1080980466318442580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 7231754255613330292744) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 7969903257133114802212) (lf 3244303) (lf 3244303))) (node (node (lf 837756402579759242) (lf 954862084163272756) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9224227824150620029098) (lf 1130480481410842632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1558295504352788506) (lf 8191210127429340741640) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 1335331) (lf 1116994970223116346) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 1130504671606538262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130857387704486) (lf 6789077440436839301140) (lf 130857387704486) (lf 130857387704486)) (lf 94567328907308))))) (node (node (node (node (node (lf 155653) (lf 918833289358835764) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1035930175990972474) (lf 11476967587) (lf 11476967587)) (node (lf 14430052547) (lf 1130525562327777302) (lf 14430052547) (lf 14430052547)) (node (lf 8121032807) (lf 5903651739295679725588) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 837755299040804892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 136347495776320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301325) (lf 1130534359763107882) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 8781623039076013375510) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 900814488306450476) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 9150621005030519259220) (lf 1482931) (lf 1482931)) (node (lf 121510330785941) (lf 5682263782215928414216) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227927) (lf 6789167522324991524902) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 963869282746941492) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107381) (lf 1130493675550572552) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 8191237149027105013768) (lf 1826911) (lf 1826911)) (lf 3408215))) (node (node (node (lf 1335443) (lf 6442975239) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1117002666804314176) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745221) (lf 1130494776672829472) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929871) (lf 8191075026037589147668) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647215) (lf 9150485866255372320796) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1117002666804461640) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1130525564609478712) (lf 14966989007) (lf 14966989007)) (node (lf 2007261) (lf 936833391868379162) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 9150548925446248644652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 125351037239386) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384979) (lf 6789077433839769534472) (lf 14564384979) (lf 14564384979)) (node (lf 3227943) (lf 909818391173873702) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682637) (lf 900822184887844922) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200551866527) (lf 1103463281961631756) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652943757470) (lf 6493920523659648335884) (lf 139652943757470) (lf 139652943757470)) (lf 3424613))) (node (node (node (lf 13221568645) (lf 9328918618) (lf 13221568645) (lf 13221568645)) (node (lf 3288653861) (lf 1144030862041055296) (lf 3288653861) (lf 3288653861)) (node (lf 14564270217) (lf 1103483074781839396) (lf 14564270217) (lf 14564270217)) (node (lf 1144045712428351662) (lf 828743702276407316) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 85769021243420) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 954875277631717452) (lf 4228243495) (lf 4228243495)) (node (lf 101553901283135817486237712) (lf 1103496271069052996) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040481) (lf 855771897110446112) (lf 1040481) (lf 1040481))) (node (node (lf 3825393673) (lf 9372026947921477763116) (lf 3825393673) (lf 3825393673)) (node (lf 12416508055) (lf 1144050653250650202) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769431) (lf 6125057697579801018376) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506485) (lf 855785091249979448) (lf 3506485) (lf 3506485))) (node (node (lf 4228112407) (lf 900822187169611834) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 1130525561656688652) (lf 1728707) (lf 1728707)) (node (lf 7181492323) (lf 7231817308207136849932) (lf 7181492323) (lf 7181492323)) (lf 3391859))) (node (node (node (lf 109960827576452) (lf 774704903854850076) (lf 109960827576452) (lf 109960827576452)) (node (lf 3825606665) (lf 125351037239360) (lf 3825606665) (lf 3825606665)) (node (lf 927853687049044106) (lf 1130507971215212582) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 7674566193072293806102) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 1144000075715657756) (lf 14027071633) (lf 14027071633)) (node (lf 4362477613) (lf 9150666036628746534988) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 138003608305758) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 1144013269854847028) (lf 50031738724379) (lf 50031738724379)) (node (lf 991289) (lf 8855473108646722584676) (lf 991289) (lf 991289)) (node (lf 136903762043081) (lf 8781397851398063046664) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260747) (lf 936856481612562500) (lf 3260747) (lf 3260747))) (node (node (lf 6509830173) (lf 9150548933142830039098) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182403) (lf 1130517865612050452) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370084) (lf 765688909446594572) (lf 134155788370084) (lf 134155788370084)) (lf 918820095219302428)))) (node (node (node (node (lf 286731) (lf 918836587893719098) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1116994970223198266) (lf 12013854883) (lf 12013854883)) (node (lf 15503909065) (lf 1130493676758532122) (lf 15503909065) (lf 15503909065)) (node (lf 8121032805) (lf 7231817312605183361044) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293082253) (lf 900805692213428252) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1144050653250650176) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1130511270421233712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523800663) (lf 7010483408616565243930) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801187861) (lf 1026915279751872556) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 117654858448982) (lf 1532083) (lf 1532083)) (node (lf 119311307415701) (lf 6493920521460625080328) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490073) (lf 8191147093527231856678) (lf 3490073) (lf 3490073))) (node (node (lf 1279038238836817932) (lf 1080962874132348980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058205) (lf 1103483072902791176) (lf 12685058205) (lf 12685058205)) (node (lf 52232909938767) (lf 7969930263337716285448) (lf 52232909938767) (lf 52232909938767)) (lf 3440987))) (node (node (node (lf 1089541) (lf 139646432968711) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 112156629106752) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 1130504672277626912) (lf 48933703852041) (lf 48933703852041)) (node (lf 110620845065368920025317422) (lf 7453223277486374420500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 8855355975473992138780) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 109958277103688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1103489673596534846) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 10256777031044682629126) (lf 1116987273641672748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716973625493) (lf 136347495694426) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384919) (lf 5903651732698609958920) (lf 14564384919) (lf 14564384919)) (node (lf 3522857) (lf 1071947978162110502) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615939732) (lf 102260621705274) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356162593) (lf 1130491476795719692) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 7453151215494289850380) (lf 53332690018385) (lf 53332690018385)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 126453166162016) (lf 11074183301) (lf 11074183301)) (node (lf 3825606695) (lf 1035945568885194816) (lf 3825606695) (lf 3825606695)) (node (lf 119311039013001) (lf 1103496268921569316) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584210993) (lf 882786897804951572) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957257) (lf 1035913683048071196) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 9150548943038434689100) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 1130517869235929162) (lf 132505178595533) (lf 132505178595533)) (node (lf 991297) (lf 7674755349754201849888) (lf 991297) (lf 991297))) (node (node (lf 3825475605) (lf 8855274923874838855732) (lf 3825475605) (lf 3825475605)) (node (lf 104465954128038) (lf 1117018059967332448) (lf 104465954128038) (lf 104465954128038)) (node (lf 8120901719) (lf 7674584199774221926408) (lf 8120901719) (lf 8120901719)) (node (lf 3506491) (lf 936849884542795832) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 918836585008037946) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 6789122472035066576908) (lf 15504007363) (lf 15504007363)) (lf 3252619))) (node (node (node (lf 1138699) (lf 810733699129049116) (lf 1138699) (lf 1138699)) (node (lf 10920940896786848186376) (lf 136347495694400) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1679437) (lf 1130525563401519142) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 6789149499130388987926) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 810742496966901804) (lf 1812111379) (lf 1812111379)) (node (lf 7583834161) (lf 9150548947436481200212) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 6789194542823244169252) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 9150485879449511854132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 32439015923739) (lf 9150666049822886068324) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006221012) (lf 7674638242969750470664) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490125) (lf 936859780147445834) (lf 3490125) (lf 3490125))) (node (node (lf 87046201075363972919820304) (lf 1080966172667232314) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 1130488178931875862) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 7969876222341210996748) (lf 61029942616103) (lf 61029942616103)) (lf 1116978478823964700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910383674) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 954873077803057216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663258818) (lf 1130504671874973722) (lf 126457663258818) (lf 126457663258818)) (node (lf 8121032777) (lf 6272613642368306118676) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 85768349941788) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 9371864833728054919240) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130525564072607792) (lf 5436465227) (lf 5436465227)) (node (lf 13872496543862660726840) (lf 6789149501329412243482) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99516339626117) (lf 900814489917128748) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 1035945568885276758) (lf 12550824083) (lf 12550824083)) (node (lf 9002984002601856041108) (lf 7674512142180183867400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 7453313359374526644262) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 1080962874132398132) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 1130511267736879112) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364418639) (lf 999873891047030792) (lf 69825364418639) (lf 69825364418639)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 112159514951756) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 1144026463994478656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532535098123517960) (lf 1130517866417356832) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140203907735783) (lf 6789149498030877360148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 954848890023739420) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8486529204579442917448) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1103500668712976446) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 6789149504627947126816) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117658348609682) (lf 1116987273641721900) (lf 117658348609682) (lf 117658348609682)) (node (lf 9002839869819446395028) (lf 126450951569498) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038103) (lf 6051252706886319079432) (lf 14967038103) (lf 14967038103)) (node (lf 3326251) (lf 972870984980430890) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 102261695447098) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 1130496974353940492) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 666609717644263436) (lf 53332689952801) (lf 53332689952801)) (lf 3441003))) (node (node (node (lf 188423) (lf 139646433230859) (lf 188423) (lf 188423)) (node (lf 7046897703) (lf 1144031961552699456) (lf 7046897703) (lf 7046897703)) (node (lf 50032947060803) (lf 1130525563267301412) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175186128) (lf 972858890352525332) (lf 16175186128) (lf 16175186128))) (node (node (lf 9731940489) (lf 1144000075715575836) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 1144026463994593356) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579089) (lf 138002266128458) (lf 132505178579089) (lf 132505178579089)) (node (lf 3187075) (lf 8191291205416773091360) (lf 3187075) (lf 3187075))) (node (node (lf 5973155861) (lf 954862082686713908) (lf 5973155861) (lf 5973155861)) (node (lf 104465551376534) (lf 1117019159478976608) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426865737) (lf 6272640657369000624136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 1071957873766760504) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 7896161328929044070458) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 1130493676355878932) (lf 42336097181701) (lf 42336097181701)) (node (lf 57731139018789) (lf 7453223273088327909388) (lf 57731139018789) (lf 57731139018789)) (lf 3187075))) (node (node (node (lf 614411) (lf 810733701947621404) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1080989262411497536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1130504672948715562) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 7969822184643240591382) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 837764092986343468) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 1026937269984690260) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 6124949611188743929864) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 828752498369429540) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 9371864822732938641460) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 9150666050922397696102) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 7969822176946659196936) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3342673) (lf 999917871512141912) (lf 3342673) (lf 3342673))) (node (node (lf 88521290514576) (lf 1035930175722487866) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840311429) (lf 1130496975025029142) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 6051207677487115059220) (lf 131407143526567) (lf 131407143526567)) (lf 900814492802809900)))) (node (node (node (node (lf 1597573) (lf 112159514787904) (lf 1597573) (lf 1597573)) (node (lf 6778429477) (lf 1026930672914726976) (lf 6778429477) (lf 6778429477)) (node (lf 1646665) (lf 1130525562596212762) (lf 1646665) (lf 1646665)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 1080949679992602652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 9150548940839411433544) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103489673193881656) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 828747000811290650) (lf 2089211) (lf 2089211))) (node (node (lf 810733704834072708) (lf 954857685043019820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112869908) (lf 1144031961552781398) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 5903633718300100444168) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522845) (lf 828753597881057318) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 1116991671688314932) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325103) (lf 1130525561388253192) (lf 12819325103) (lf 12819325103)) (node (lf 140202699579599) (lf 5903624713299868942348) (lf 140202699579599) (lf 140202699579599)) (lf 3440993))) (node (node (node (lf 4630814725) (lf 1117009265149542484) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1026937269984591936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 1130534359092019232) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735727) (lf 765693307493105684) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354318986) (lf 963856088607408156) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449485359) (lf 1144024264971468872) (lf 7449485359) (lf 7449485359)) (node (lf 44535388905489) (lf 138001460822078) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204511576254) (lf 7231952427191074488352) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 5972877333) (lf 1080958476085968940) (lf 5972877333) (lf 5972877333)) (node (lf 12416606375) (lf 131948912394330) (lf 12416606375) (lf 12416606375)) (node (lf 48934106603593) (lf 7453205256490795139080) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375413) (lf 8191327243009885143088) (lf 3375413) (lf 3375413))) (node (node (lf 6375612447) (lf 7822320309438543102010) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7674521151578461880332) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309935))) (node (node (node (lf 4899086345) (lf 6641602571436743295004) (lf 4899086345) (lf 4899086345)) (node (lf 7046832165) (lf 7114276928) (lf 7046832165) (lf 7046832165)) (node (lf 99739700883462732043010058) (lf 1130496976098770982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16174940336) (lf 8191048005539336503318) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805715081) (lf 9150620974244193681436) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 138002668781648) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619))) (node (node (lf 5973155849) (lf 1026919677798383668) (lf 5973155849) (lf 5973155849)) (node (lf 466997) (lf 139646433312864) (lf 466997) (lf 466997)) (node (lf 8120967257) (lf 7674593206973476683784) (lf 8120967257) (lf 8120967257)) (node (lf 3424585) (lf 7674755369545411149892) (lf 3424585) (lf 3424585))) (node (node (lf 14966841503) (lf 9150539925943575281722) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 1103483073708097556) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603336999258325028) (lf 6789149493632830849036) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 774704907143184412))) (node (node (node (lf 1663115) (lf 837755296893321244) (lf 1663115) (lf 1663115)) (node (lf 96218878664867) (lf 1080990361923141696) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 1130517867088445482) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7453367393773962166294) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 837764095133827116) (lf 14161207443) (lf 14161207443)) (node (lf 131953275027600) (lf 1117009263874277460) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522401300) (lf 7453115184498247565320) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260687) (lf 8191264186018032074788) (lf 3260687) (lf 3260687))) (node (node (lf 837755303000948874) (lf 8855392017465150701620) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 9224227824150620029082) (lf 1130484879457419272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 855758702970912776) (lf 14832804045) (lf 14832804045)) (lf 3473749)) (node (node (lf 2617548835) (lf 1144016568389992506) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1130507970141470742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 7010438369321756573716) (lf 66527500755045) (lf 66527500755045)) (lf 1026915282369413164))))) (node (node (node (node (node (lf 286725) (lf 954862086377865268) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8855473085556978401338) (lf 12013838499) (lf 12013838499)) (node (lf 15503794371) (lf 137998776467478) (lf 15503794371) (lf 15503794371)) (node (lf 7047274569) (lf 6051225691885624573972) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017446539126980612) (lf 837755299711893532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654346) (lf 139646433312832) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793800333) (lf 1103483075587145776) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007221) (lf 6051252716781923729434) (lf 2007221) (lf 2007221))) (node (node (lf 3557007381) (lf 918828887084367916) (lf 3557007381) (lf 3557007381)) (node (lf 12550840499) (lf 1117009263874359380) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 5903624711100845686792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 765703203097755686) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 9371909858729212428340) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 1130494775062216712) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 882780300735184904) (lf 53332690034775) (lf 53332690034775)) (lf 3424599))) (node (node (node (lf 1597587) (lf 6442975243) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1144024264971190336) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 1130496975696117792) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574799) (lf 720657311219318804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723245044590002182) (lf 9371846795140289593372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 1144024264971337800) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 134702523285560) (lf 16040730831) (lf 16040730831)) (node (lf 2007229) (lf 8191327230915257237530) (lf 2007229) (lf 2007229))) (node (node (lf 954862087519248516) (lf 94564443177004) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 99517816152213) (lf 126450683084890) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 7674521149379438624776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260711) (lf 936839988938145830) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 918836583665762362) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 1130484879725854732) (lf 17114325167) (lf 17114325167)) (node (lf 139652943691934) (lf 6789068428839538032652) (lf 139652943691934) (lf 139652943691934)) (lf 3457381))) (node (node (node (lf 10000375941) (lf 9329000538) (lf 10000375941) (lf 10000375941)) (node (lf 3825524773) (lf 117653784674368) (lf 3825524773) (lf 3825524773)) (node (lf 119311039013061) (lf 1130507971080994852) (lf 119311039013061) (lf 119311039013061)) (node (lf 1974385) (lf 855765300040679444) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 1080949679992815644) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 8412670172889455689804) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298487312) (lf 1130525565414785092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1040449) (lf 7453367399271520305184) (lf 1040449) (lf 1040449))) (node (node (lf 5972877321) (lf 837768491032854580) (lf 5972877321) (lf 5972877321)) (node (lf 12819259543) (lf 1035953265466703968) (lf 12819259543) (lf 12819259543)) (node (lf 6510288983) (lf 6272631650169745866760) (lf 6510288983) (lf 6510288983)) (node (lf 3522869) (lf 882806689014251576) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 9150485882748046737466) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 134699570495500) (lf 1859779) (lf 1859779)) (node (lf 15504023779) (lf 7969687071156861091852) (lf 15504023779) (lf 15504023779)) (lf 3424627))) (node (node (node (lf 109960827576452) (lf 774704904928591900) (lf 109960827576452) (lf 109960827576452)) (node (lf 7046897713) (lf 126450683084864) (lf 7046897713) (lf 7046897713)) (node (lf 927853687049044106) (lf 1130514568285077542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 7969714098252183502870) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 9372062967922403770396) (lf 14027202705) (lf 14027202705)) (node (lf 3288702993) (lf 9372026965513663807564) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 1130534363252768862) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 747687705076613156) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 7896107282434980642868) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 136903762026697) (lf 6494019600652427411464) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391821) (lf 8191327254005001420868) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 9371909862027747311674) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 1103500665894404116) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 7969786150348663422988) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 954848892238331932)))) (node (node (node (node (lf 286739) (lf 954865384912748602) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1144016568390074426) (lf 15235080355) (lf 15235080355)) (node (lf 15503909059) (lf 1130494776270176282) (lf 15503909059) (lf 15503909059)) (node (lf 7047258185) (lf 7969687075554907602964) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479126669) (lf 954848888547180572) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 918844281589432392) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130514568956166192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798679) (lf 7231844337501482516506) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 94565114052652) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466531) (lf 1117010363385856086) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 6789068426640514777096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522841) (lf 792724800862027814) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397525) (lf 1026919677798645812) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 1130504670667014152) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451415) (lf 8191291192222633558024) (lf 69825364451415) (lf 69825364451415)) (lf 3473755))) (node (node (node (lf 872488965) (lf 109957605818375) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 1026932871938015296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874249) (lf 1130507970812559392) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332567638062) (lf 7674584206371291693076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 9371864809538799108124) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 1080973869248675912) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1827023) (lf 1130511271360757822) (lf 1827023) (lf 1827023)) (node (lf 8523735135) (lf 6789140497428692369440) (lf 8523735135) (lf 8523735135))) (node (node (lf 10671546515) (lf 1026915279752134700) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 139646433230938) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038163) (lf 7231817306008113594376) (lf 14967038163) (lf 14967038163)) (node (lf 3195179) (lf 7969786166841337839658) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939724) (lf 102261024358458) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592305) (lf 1103472078054785036) (lf 4362592305) (lf 4362592305)) (node (lf 6510338137) (lf 7674512144379207122956) (lf 6510338137) (lf 6510338137)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 136347495694343) (lf 13221666949) (lf 13221666949)) (node (lf 3288653833) (lf 117654858416192) (lf 3288653833) (lf 3288653833)) (node (lf 972891882211803272) (lf 1130517866685792292) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129856716849) (lf 7674755343157132083220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 85769021292572) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 9371909871923351961676) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595529) (lf 1130522267282505802) (lf 132505178595529) (lf 132505178595529)) (node (lf 925793) (lf 7969903254934091546656) (lf 925793) (lf 925793))) (node (node (lf 5972959253) (lf 9371783757939645825076) (lf 5972959253) (lf 5972959253)) (node (lf 104465954128022) (lf 1144039658134208608) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287332425) (lf 7969732104954111623176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522875) (lf 8781587028970692018232) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 918836585679126586) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 1130488178797658132) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 7231844329804901122060) (lf 15504007331) (lf 15504007331)) (lf 3408249))) (node (node (node (lf 106507) (lf 7379508363183486566428) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 139646433230912) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 137999850209318) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7969741119849947774998) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 810742497369554988) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 116554675732564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134467) (lf 5682227753418909384712) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 918833286070501428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 9372063007504822370404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354006221000) (lf 7969786148149640167432) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178833) (lf 972891875701358672) (lf 3178833) (lf 3178833))) (node (node (lf 88521290514576) (lf 1116994970223067194) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907571875973) (lf 1130491477466808342) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012188368994) (lf 8191327223218675843084) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 837764092583575559)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 963880277192015936) (lf 1351717) (lf 1351717)) (node (lf 126458200129730) (lf 1130507970409906202) (lf 126458200129730) (lf 126458200129730)) (node (lf 61030076604459) (lf 6493974571253223391252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 1026906483658850332) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 954873078608461896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 138000521297968) (lf 6376005711) (lf 6376005711)) (node (lf 16712106200) (lf 747682207518474266) (lf 16712106200) (lf 16712106200))) (node (node (lf 117108525670533) (lf 918828888023990316) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 117654858498134) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 7969660047360073564168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293467) (lf 7674674288259443916838) (lf 3293467) (lf 3293467))) (node (node (lf 103914386186389) (lf 1116991671688233012) (lf 103914386186389) (lf 103914386186389)) (node (lf 96114251527134608856825886) (lf 1130514566271811592) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 1071931485487693832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1026932874555457612) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 963886874261880896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532535098593320968) (lf 1130522264463933472) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507192058063) (lf 747678908983590932) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433759) (lf 8855392004271011168284) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 8855464086054305038408) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 1130522266477199422) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773386943) (lf 747685506053357600) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214780949) (lf 1144008871808598060) (lf 2214780949) (lf 2214780949)) (node (lf 9002857884217955877012) (lf 1080990361923141722) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917878962176150) (lf 6125039683181291503624) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457325) (lf 828759095439196208) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 1080966172667019322) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1130500272888872972) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 8781316788803793485836) (lf 6510338081) (lf 6510338081)) (lf 3457387))) (node (node (node (lf 319495) (lf 139647305891936) (lf 319495) (lf 319495)) (node (lf 7046750217) (lf 6443188288) (lf 7046750217) (lf 7046750217)) (node (lf 58829979623499) (lf 134701181108260) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175186096) (lf 1071938082557460500) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805715085) (lf 9150611967044938924060) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1026932871938179148) (lf 16040452267) (lf 16040452267)) (node (lf 132505178546321) (lf 1130534361910591562) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195139) (lf 936836690403262496) (lf 3195139) (lf 3195139))) (node (node (lf 3825475593) (lf 963869282075672628) (lf 3825475593) (lf 3825475593)) (node (lf 1515577) (lf 1144040757645852768) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 6494001586253917896712) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 8191327250706466537534) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 954865381624414266) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1130494775867523092) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 7969732107153134878732) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3219847))) (node (node (node (lf 1155211) (lf 8855247889082935050268) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1117018059967332416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104516) (lf 1130507971483648042) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056371) (lf 828744801788035094) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 7379535393577343860780) (lf 14161191059) (lf 14161191059)) (node (lf 131953275027628) (lf 1035944469373648980) (lf 131953275027628) (lf 131953275027628)) (node (lf 1531272257522516036) (lf 6272523563778688778248) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162383) (lf 882795693897973796) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 954862083492184116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 1144050653250650218) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 828737105206640648) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375445) (lf 8781650096957661364312) (lf 3375445) (lf 3375445))) (node (node (lf 10805821584) (lf 102261695709242) (lf 10805821584) (lf 10805821584)) (node (lf 125908377182341) (lf 1130500273559961622) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 6272568606372032331796) (lf 15504007335) (lf 15504007335)) (lf 94564040146951)))) (node (node (node (node (lf 1204363) (lf 116557561364544) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 1035937872303685696) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 137999044902938) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7453205263087864905748) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 1116978477548437532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 109957605965896) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1103496270263746616) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 8191210137324945391642) (lf 2056379) (lf 2056379))) (node (node (lf 954848892909928580) (lf 954857685445673004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11363446580124630417428) (lf 9150611998930776129622) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12618104422856315822162) (lf 6051207670890045292552) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3178785) (lf 8781478932684030279718) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 1144013269855191092) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325087) (lf 134699302060040) (lf 12819325087) (lf 12819325087)) (node (lf 140202699579551) (lf 6051198665889813790732) (lf 140202699579551) (lf 140202699579551)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 117657073041494) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1035944469373550656) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 1130494776941264932) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 6789194534027151147028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187857) (lf 9150548916650155622428) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 9150666034429723279432) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1130534361105285182) (lf 62128917192781) (lf 62128917192781)) (node (lf 1148555359906676926) (lf 7674674284960909033504) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2214780937) (lf 1116987273641803820) (lf 2214780937) (lf 2214780937)) (node (lf 12416606359) (lf 136347495776346) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882133) (lf 7674566185375712411656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 972874283515314224) (lf 3391797) (lf 3391797))) (node (node (lf 2080595991) (lf 7896107285733515526202) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 6051225687487578062860) (lf 1859683) (lf 1859683)) (lf 3342703))) (node (node (node (lf 598025) (lf 774704902110019612) (lf 598025) (lf 598025)) (node (lf 3825508361) (lf 131948912263232) (lf 3825508361) (lf 3825508361)) (node (lf 99740291179273090748661770) (lf 1130500274633703462) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 6493974572352735019030) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 9371981903129110954012) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 9150621000632472748108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823225868432) (lf 1130534362313244752) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3285391) (lf 6789149506826970382372) (lf 3285391) (lf 3285391))) (node (node (lf 10330573028833030733832) (lf 98963160563764) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 8120639541) (lf 1117024657037197408) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 7969741112153366380552) (lf 8120901705) (lf 8120901705)) (node (lf 3490121) (lf 909834883848290372) (lf 3490121) (lf 3490121))) (node (node (lf 8191210140627843104918) (lf 9371900854828492554298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571876035) (lf 1130504671472320532) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603338648727093284) (lf 747674510937079820) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 810733704162213916))) (node (node (node (lf 1155085) (lf 7379535384781250838556) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 1117019159478976576) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1130522265135022122) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126034062429536434) (lf 7674728322658879438870) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013756563) (lf 837764095804915756) (lf 12013756563) (lf 12013756563)) (node (lf 131953275011216) (lf 1144030862041153620) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510599237843) (lf 7674476113383164837896) (lf 121510599237843) (lf 121510599237843)) (node (lf 3293455) (lf 936838889426518052) (lf 3293455) (lf 3293455))) (node (node (lf 837756402512576650) (lf 9150539922645040398388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150619963546) (lf 1130485978969063432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 7453367386077380771848) (lf 14832803997) (lf 14832803997)) (lf 3490133)) (node (node (lf 2885984291) (lf 1026922976736215098) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1130514567211335702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 7674521155976508391444) (lf 57731273498697) (lf 57731273498697)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 548869) (lf 98965375418420) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 9150620990736868098106) (lf 15235063971) (lf 15235063971)) (node (lf 14430101705) (lf 1130534358420930582) (lf 14430101705) (lf 14430101705)) (node (lf 62129454227529) (lf 6272586620770541846548) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000834017453136398098442) (lf 8855274910680699322396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837764100167843978) (lf 1117024657037197376) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990906280989769924) (lf 1130504673351368752) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 6272613645666841002010) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704491029) (lf 94564040310828) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 9150666041026793046100) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 6051198663690790535176) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326231) (lf 6789194543922755797030) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 98962489688116) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107357) (lf 1130496974085505032) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701915) (lf 7674755336560062316552) (lf 69825498701915) (lf 69825498701915)) (lf 3359067))) (node (node (node (lf 1597603) (lf 9328918592) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 954875276826345536) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1130500274231050272) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 6125057704176870785044) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187979) (lf 918820092333621276) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 1026930672914923592) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695947) (lf 138001058168888) (lf 1695947) (lf 1695947)) (node (lf 1810621) (lf 972862188887408666) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 1035922479141044268) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 7114326106) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967054551) (lf 7969669054559328321544) (lf 14967054551) (lf 14967054551)) (node (lf 3309863) (lf 972868785957175334) (lf 3309863) (lf 3309863))) (node (node (lf 6936696433977169445004) (lf 954865381221597242) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325151) (lf 1130485979237498892) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915261587614) (lf 7010429357724455305228) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3506533))) (node (node (node (lf 11074117765) (lf 136348770959450) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 117654187327552) (lf 2617548809) (lf 2617548809)) (node (lf 114912455598217) (lf 1103489671851704356) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856913489) (lf 7453367392674450538516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731785) (lf 1144000075715526684) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 9150539935839179931724) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 134703328591940) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 991345) (lf 8191237162221244547104) (lf 991345) (lf 991345))) (node (node (lf 5973155863) (lf 837768493180338228) (lf 5973155863) (lf 5973155863)) (node (lf 12013854871) (lf 125351439925344) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882121) (lf 6493992579054663139336) (lf 66526426882121) (lf 66526426882121)) (node (lf 3359035) (lf 909828286778523704) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 9371846811632964010042) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 137998105378828) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 6051252709085342334988) (lf 15369789635) (lf 15369789635)) (lf 3473779))) (node (node (node (lf 13422895236) (lf 9150359765465805717532) (lf 13422895236) (lf 13422895236)) (node (lf 7046832137) (lf 7114326080) (lf 7046832137) (lf 7046832137)) (node (lf 113263389532298) (lf 1130517866820010022) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 720658410730946582) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 810742495222071340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7583703085) (lf 9372062994310682837068) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 134706147213416) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 900818887560986676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16644513972) (lf 1117018059967381604) (lf 16644513972) (lf 16644513972)) (node (lf 1117012018962530504) (lf 765686710423339016) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440973) (lf 972885278631592004) (lf 3440973) (lf 3440973))) (node (node (lf 4362346513) (lf 102261024571450) (lf 4362346513) (lf 4362346513)) (node (lf 125907840344261) (lf 1130525562193559572) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788124324) (lf 792710507210866700) (lf 134155788124324) (lf 134155788124324)) (lf 85771235885084)))) (node (node (node (node (lf 548883) (lf 102263910252602) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 9372026955618059157562) (lf 12013887651) (lf 12013887651)) (node (lf 15503909071) (lf 1130496975293464602) (lf 15503909071) (lf 15503909071)) (node (lf 8121098345) (lf 6051252713483388846100) (lf 8121098345) (lf 8121098345))) (node (node (lf 112711552868493) (lf 963856087936139292) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8412634141893413404744) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 1130517867491098672) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 1116987273641459756) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466515) (lf 1144031961552732246) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834406084) (lf 7010429355525432049672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162395) (lf 7010591501604692099110) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397517) (lf 1035926877187604532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 1130507969201946632) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 936823496263729160) (lf 52232909938719) (lf 52232909938719)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 109960491696200) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631049378) (lf 1035940071326974016) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333745161) (lf 1130511269347491872) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361578709332299202606) (lf 738671709728833556) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 954848889352650780) (lf 1302667) (lf 1302667)) (node (lf 846771849111306380) (lf 1117002666804510792) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1958095) (lf 1130514569895690302) (lf 1958095) (lf 1958095)) (node (lf 8523735103) (lf 738678306798600224) (lf 8523735103) (lf 8523735103))) (node (node (lf 14429642899) (lf 94565114314796) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 1117018059967332442) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 7674539163777948139528) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244331) (lf 792726999885283370) (lf 3244331) (lf 3244331))) (node (node (lf 8117414155484147122316) (lf 1026922976333267002) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592289) (lf 1130493675819008012) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 7969660049559096819724) (lf 53332690018337) (lf 53332690018337)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 136348770959456) (lf 13221798021) (lf 13221798021)) (node (lf 7046832167) (lf 1080981565829988416) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 1103500666968145956) (lf 1663051) (lf 1663051)) (node (lf 62129454063665) (lf 909808495569223700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 1080949679992864796) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 112156629221452) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579145) (lf 1130525565817438282) (lf 132505178579145) (lf 132505178579145)) (node (lf 925761) (lf 909815092638990368) (lf 925761) (lf 925761))) (node (node (lf 3825377289) (lf 900818886352961588) (lf 3825377289) (lf 3825377289)) (node (lf 101167016493206) (lf 126450951569504) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769429) (lf 8191093033839028895752) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211583) (lf 972878681561825336) (lf 3211583) (lf 3211583))) (node (node (lf 14966595743) (lf 8855355991966666555450) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1130491477332590612) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 7453205258689818394636) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3449251))) (node (node (node (lf 221195) (lf 810733701276532764) (lf 221195) (lf 221195)) (node (lf 58827831877675) (lf 1035953265466703936) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1130534359494672422) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 747680008495218710) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 8855247897879028072492) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 116555346821204) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 5903588682303826657288) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 792723701350400036) (lf 3260685) (lf 3260685))) (node (node (lf 87421711769747) (lf 918833286473154612) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629402) (lf 1117019159479009382) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354006204616) (lf 8191147077034557440008) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211601) (lf 8781623070961850581072) (lf 3211601) (lf 3211601))) (node (node (lf 88521290514576) (lf 1144016568389943354) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377247941) (lf 1130493676490096662) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238713586335782) (lf 5682272796012252938260) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 837764098019508268)))) (node (node (node (node (lf 1204357) (lf 1144016569262653498) (lf 1204357) (lf 1204357)) (node (lf 3557138469) (lf 109957203165248) (lf 3557138469) (lf 3557138469)) (node (lf 126458200178888) (lf 1130514567479771162) (lf 126458200178888) (lf 126458200178888)) (node (lf 1630363545429098570) (lf 6789122476433113088020) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 1035913683047809052) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 9150539933640156676168) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 1130534360165761072) (lf 7449747535) (lf 7449747535)) (node (lf 16712106168) (lf 765696606027989018) (lf 16712106168) (lf 16712106168))) (node (node (lf 117110136348821) (lf 918828888426643500) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638464533) (lf 1080981565830070358) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 8191020976244990836744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3440925) (lf 7969822193439333613606) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 1144013269855109172) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719620923834398) (lf 1130517864806744072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 5534689831825006821388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1117004867103031372) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682631049348) (lf 116554273030208) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 1130525562998865952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192058031) (lf 6789167512429386874900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 9150539909450900865052) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 9150611991234194735176) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1130525565012131902) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204511707358) (lf 7969759139746015428640) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1543675913) (lf 9150611975841031946284) (lf 1543675913) (lf 1543675913)) (node (lf 9002857885867424645268) (lf 1117019159478976602) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 6493974564656153624584) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 7969876242132420296752) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 1116994970222854202) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1103483073171226636) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7231799293808627335180) (lf 53332287299617) (lf 53332287299617)) (lf 3539307))) (node (node (node (lf 1122313) (lf 136348770959466) (lf 1122313) (lf 1122313)) (node (lf 3825606693) (lf 125351037190208) (lf 3825606693) (lf 3825606693)) (node (lf 58829979639883) (lf 137999715991588) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124760752) (lf 5903651740395191353366) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 9371972895929856196636) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 1117004865827766348) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118984) (lf 1130525566220091472) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3219847) (lf 972865487422292000) (lf 3219847) (lf 3219847))) (node (node (lf 5972959241) (lf 98962086821940) (lf 5972959241) (lf 5972959241)) (node (lf 4362543157) (lf 131948912394336) (lf 4362543157) (lf 4362543157)) (node (lf 8120901717) (lf 6789149491433807593480) (lf 8120901717) (lf 8120901717)) (node (lf 3227973) (lf 972881980096708670) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 954865382027067450) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1130496974890811412) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 738667311682322444) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3416479))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 1144039658134208576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495237412451287052) (lf 1130511270018580522) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7969849206241004863510) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 7527109346167288709164) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328720) (lf 116555346870356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522515988) (lf 6493884492663606050824) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211535) (lf 7674755351953225105444) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 8486457135990288580660) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911211163) (lf 9372063014101892137072) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 8781478916191355863048) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391829) (lf 1071975465952804952) (lf 3391829) (lf 3391829))) (node (node (lf 10805805200) (lf 1080966172667281466) (lf 10805805200) (lf 10805805200)) (node (lf 8412670172896167502018) (lf 1103483073842315286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 6493929535256949604372) (lf 16040911015) (lf 16040911015)) (lf 94567328858156)))) (node (node (node (node (lf 1335435) (lf 117657073008704) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 109958276907072) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729796874309) (lf 1130534358689366042) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929895) (lf 7674566191972782178324) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 1144000075715313692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 1035937872303833160) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103500668310323256) (lf 14027448523) (lf 14027448523)) (node (lf 2056413) (lf 7674728324857902694426) (lf 2056413) (lf 2056413))) (node (node (lf 954862087519248530) (lf 9150539918246993887276) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1387137825643986964) (lf 1144031961552863318) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104419557713788950) (lf 6124994647185017716744) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3277089) (lf 8191210143922015158310) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 9150666023434607001652) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325179) (lf 137997836943368) (lf 17114325179) (lf 17114325179)) (node (lf 139652943757518) (lf 6124985642184786214924) (lf 139652943757518) (lf 139652943757518)) (lf 3375461))) (node (node (node (lf 10000343173) (lf 117654187327495) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 1080980466318344256) (lf 15503581351) (lf 15503581351)) (node (lf 14564335817) (lf 1130496975964553252) (lf 14564335817) (lf 14564335817)) (node (lf 1080995317645164718) (lf 792714905257377812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 9371909845535072895004) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9372026963314640552008) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 1103492972534120516) (lf 62128917192777) (lf 62128917192777)) (node (lf 1040505) (lf 7969822190140798730272) (lf 1040505) (lf 1040505))) (node (node (lf 3825475607) (lf 1144008871808679980) (lf 3825475607) (lf 3825475607)) (node (lf 12819308711) (lf 139646433312858) (lf 12819308711) (lf 12819308711)) (node (lf 5973401685) (lf 7969714090555602108424) (lf 5973401685) (lf 5973401685)) (node (lf 3424565) (lf 8781623053369664536624) (lf 3424565) (lf 3424565))) (node (node (lf 4228112411) (lf 900822186095870010) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 7527046286976412385308) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046897701) (lf 136347495645248) (lf 7046897701) (lf 7046897701)) (node (lf 99740291233317385855918090) (lf 1103483074916057126) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 6789122477532624715798) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 1080949679992946716) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1117004865827848268) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130525566756962392) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7674593222366639472676) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1080962874132135988) (lf 1269787) (lf 1269787)) (node (lf 532537) (lf 1144046255204073568) (lf 532537) (lf 532537)) (node (lf 119311441764553) (lf 8191102041038283653128) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162443) (lf 7969930296323065118788) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 963872580879171642) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1130507970007253012) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 7453250294686092181516) (lf 125909316706469) (lf 125909316706469)) (lf 837755301926486044))) (node (node (node (lf 42334217805837) (lf 7527109337371195686940) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 1144040757645852736) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1130525563669954602) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 7674755344256643710998) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 9150422824656682041388) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1026937270387376212) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 630578721601978376) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 972867686445547556) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 9371900851529957670964) (lf 1286173) (lf 1286173)) (node (lf 9224218816401005428890) (lf 1130488177992351752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832738461) (lf 7674728314962298044424) (lf 14832738461) (lf 14832738461)) (lf 3539285)) (node (node (lf 2886000675) (lf 9150611983537613340730) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1130517865746268182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274597) (lf 7969669061156398088212) (lf 7047274597) (lf 7047274597)) (lf 837768496066019380))))))
set_option maxRecDepth 524288 in
private def p31880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ee66398c25069204fc5f9485da0ae0cfc82682d70d421a7c34e869b190e41a41d483490152074c0d68bb910ba2fe4615906f026a018401f8bdc90bb0a3c8398bed17d60ec40c1885ca0e704e409f8bcf20b241ca83acfc5182d2ee65dc8bab027e2e9a834c2d7206d419e06d86dc8dc3034424b86e085db0bb405247398e72125c5cb4c87867e0b5c34e869b205e321a82cc03f00c1321e6438c27069204fc5fa5057867e416416b905720d2075c0e69066a0e7050c5c050718f961c0a837cc2b027a2e32836c7030f961be2833c04720da01848338b8d04ca2e7a836cc2717ea04fc643506b88820192834c2d72065419e1318267194d1ce615d9061172e1b86052864d05db1bf417686e10e71419630a8bfca0c701bc0388c0ea0c303440648b96a0b30b5c34e869b20b20ea282fcc0f037a2fca82ec0750336406282cc0a903ae073482e833f2046416282ecbef184204d409e8bd317060114030505b9f8a30c2389c7b90e25416682c8b8904ba321a82cc25904ae2e3282bc69d0d3602a41d448638d3a0824144447d83fa01c4240847d1992335401d83b700251fd601e806484e309c482b833f19523164431904b04ba1fd282bc27118b2218c8258c6f048e1fd2828c2d307511fd68118ba084e3218c82582710546011c64b90510fea31ba828d05103ae301c0e68c3b067e04fc654505585ae0d3a829c18f2075414682990511741414e81982d718de218c13882a3049a325a828c863008e412c030486390c602bc829486384e241348218c3b0d42218c157905303ae301c09e813520a1414e1389041209941465f48ba100963f22827c7d50e21218e5e48271209a410c61d80c110c60b34036828b0d3a1a6c14d828918b2008c01380350fee307c0c180810dd21b4c38783a9016e076c0eb846919ca301c66a80ed0ae205a2826c6a10d3a0ab4158807905a6411a825c69d0d36403e054900ea0930ac4823c2030511411638887d50ded410e0e690418d3a1a6c81fc2cd075140f616b83a8a0771a7480dc07702f11c9680d818300ea2f22138c69d0d361c9481b8271192e0ea405482f2a06f1a7434d902f839a0ea2138d02d190609c41468c59051e2f243928c3b205e40dc5d05039849a31ba81bd03303ae40d609e8c06a0671a74818c69b075140be023902781a601823fbc1d320051c96055902d190609c41668c97051a31641478bc905ae1fdc63747058e0a1ee439247f7808e1fd6030824d174109c6138869d0d361fd41d44271a04e09c23fac0ab05ae0b346378c97049a090c5d08c590dbb010403042718fee1fd436e902d190602a40ed81d703a607346728c07183e03b41389014a05b1a7480fc079203d1f6e0c187daa05711f42334fb180f63ec2814c6e10e4d409e0ed81d319ca307c812c5712029408e01e80608f631f5c3d850218e4e029437086fc8ec71a743b1501f85a60a1211bc69b0b4908be1178019046d407622480668dbb06cc34e869b0dba0ea2431c1b30d3a06d40db8c1f180e01dc3b146dd83661a6c05880b90dba1a740e281c1180e307c3b1c0f702f91b762d28ce484e3307c61d901b202e01bc350869f0d3a15c449488f904e2218c0b481ad03561c44389804501361b5c36e846b0dee1d8c22d80a5076e033c664848119b9406e0bf818103062fa45e49019808a025a80bc499202b3f1466a501385ae40461008240a01f02ac1d4500d80860192805c01b2013009c116500780863e32802c69f0ce619ac1f4850ea0071a74800c07702f93ffe0ed8ffd895a16927fdc0b707511ae631986b89ff31a0c1f2857b0a1d3fa67f487468417082c106867c9fef19fc2b28694811b02342474ff582c606227f9c7cd0e7b1f5c39e4fed8d0a3fb27f8c0e303e53fbe346851c9fdb0c0c1984feb9f6a00a27f4c7d90e753f9e27184f68e2f1c5c3bcc7cf0ef11e3e34d86b88f0f19fc34b470b8e860574372c6e50e151b9e37387870ae51d2e2ba836f0f1e1e743a54fe58eea3f8e3ec87869fc303841794fdf8cfe1a523e2c6690f161f3c3e24fdd8a3a1dd43c0c7d90f013f6e34e837b06fa0c441414fd99fa619f27ebc7170e7f1f3c39f4fd589ca15d27e9c023004a173a7e8c21105aa0a0a26ec2d10505135e26b80ad09b93f3e27084f49e6f005c01283f89bd737ac1498f369f9b0dec7df807904060b4c1414fcb8a6614b40804fc981ba0182192c32501e6046a7e3c3c108c53f1603d84a7078211a27e1c0ef02353f0608d802304650dfe34e838506fd3efe34e837e9f7b12b40ec85330b413eee05680b703dd3ee61c18305065d3ede05980289f6b0814103867c9f67129c2084fb1895211a27d7c32b02353eb60718fab8896018a7d4c6530cb60b3c25880ba9f4f03d42784fa58cee14d27d1c0db039607ba7d0c0db00c13e7e06d844900c53e7634d8f911f2507de077811c83e307dc05481f09f37243c1c289b68d3319fc34c4f99816a07ca7cbc0dd00c93e5607082fa88c701ec25384629f272e542b88b9a8b47128421c83b90825167e2d180b70b3d3e460e784a30b493e3e250844108253e3606f844700c53e2e250844108213e26115822300513e1e2bf838d0d513e162bf86a89f070b5414247a18fae1e827c0c4550af13dfe07f81769efb13a427580289ef716142a0c4e50ae510c62a084b708613de625c84bf15ad) (ReplayFast.packedGroup 6 0x804195804b0466048428585e08c63099c61c813d18090c5e3188c111336302418b8b7f04c609346098c0d068641ea18bc99b181218c46088317179a1a8434f803f00c2409c05580df035a421460c8c1f0cae193446f81e11501266e18b8bcd13362dfc85cc03f1f41266e31890cf182118c618b8bcd21722dfc31889490686266a318d0db00b230540288beb216e04f41658c0901c20bcc145863103e91c0e3b987530de518c65f581c3015e073c4318c1b181e418c15f8fc5182e126405286f70df21bf43ea87cb0f2a1cb43b087030f7609d40fc8011001a0904230812b0bd217dc2c68631183d436e34d869d20860b3460483a903ae41ee09e8bea9337304c1348c1c8de31cc43ca86f09167035c15182f28d2f01d406b82a320f50c5e08186a10cd619d4459831706621a5a18bc3171816040c34d869d21b62dfc4cd8041204e01847d09089015602a444c88e3110a0ea41c88c14a1bb03840fa46e38dc61dca459c31506b6304c1b390db11662dfa86dc13717d60d0c4a4cc0d04aa307218bc1030d4219ac33a8215066a252418b8c1306ce22cc5bf8247181a0d0c09b8bea9167040c34f866b0ce6266c45985110a2a159486cc04300cd266e350869f035e41a481349498cd61a840818675042a0cd434d869d129226744ae86970722305419f8c0d049230724bcc20905a20a22439c8b312f2041c43948b3820a04244594697982619ac1b1869713351b7e39880130f2a1b7a86bc017007a43560d8817aa1a71ee437d50d1a1a22fb40ab8b7ca1a305140a08b80986b300461a813d1731433e1338c1ca19b02a482c50cb8ca21902826c1cd20861a84335867521161fdc82983310046005c826822ca1931b0c4c847898fae1e22863c6c50da22d6a862c6fd0149430e60a876317f54306821904ca17f2fac8458bca8eef1f5c3bb50bd86020c6a85dc30106dd42e606e90589413193450450b78cea0d4a85ac301063142ce7e28caea16332bc24d8cbca15f01dc34e8287050a008c05a9002a15b2a143658b748ec707443b150ab80ee1a74078819302f5417606a905ca153303c30a8c168da70b7c42e86d30496099463646d385be21743698c61049e329a7c9cf9316fd429e25280baa14b12c42d246d385be1b4c849509d84ce31b2842c03f2109423e24c908ea133096461e509781a62812845c0f10fed406605480af20314226844908b174a06045d4508b830e060c5e65089979e30240c28baa8daf058c5ee46d38dae1b4c16d903705be421401f8041212e0d041218bd3026a2fba842c69b00c202b406f90838cb61902819c32b045937ae16d903298a31a741d446d385ca06cc36b8c512006005c7d082e50dae31440d9900301e2005c03b869d02f21a8434f86d298a306cc6f5906918a2420606d81ec9bd73e84628c3410c4d2f76180908a8da7409c0d84627a1062fac0da8bec85cb0b7c138909300aa0aec17280cd17ba42148528073014a1bd4369876d0c4d236684e90811765189e34e869b2132077c849885d04e21a8434f8017007a00fc3fb81b10c4e429c33884410caa17e48448c1919b617ac46c4627807a41340218041019a217413886710966193432b90a70836110c26384c30bf216dc23686271bd63142853c01b10ba19c403480ad0bf2104a852d0931f8a426e1278cd2a10b125c24d8f9ca0c3076c2d24f9d9f8a332c06f844100d12f7684986d7849a093c5cf42e99f8a31e2172d09304e2426c172824d17010b9684d83410576073481b80ab016202e416981ed02fe4214172904d012a414c23386d717ba03248308b8716fe3e7430a82e914b52f768318bdc8daf418c60b8bfd172a03b406486d6a10b1a6c24b849b093a3f146658f91199d0b967e282e5049a2e5236dc7cb0e450b960bf903705a602e40e6834100aa0aec03990a520a61b6c30a82e517bb09345be8b7f01da1b5a172c0c920c22dfc7ce82e512511b5e02a869b014a41b437b824d0a321b5c5bf85a90e223e4c0b446db97e62f7484286daa14b01cc0bf81cd00aa0aec85080a50dee1b5c39690a517e62f7436d818d2145429603982bb03fe18541268275051e2de2851cbf317ae04dc5c350a18192030c5bc509f848609345c1509d85260a3c61f509ba136073406d81ed00c241a400b9002a1371a7434d90972133403c03050978082090c6105093868221745f890931846073481b9095815607d2849c13d026a05045c28bd518d200fc2218066a123126c847cfc518c941b602980a520da04aa846c0d10149422e18c8fe906dd1d1e3ec8746a11319343248cdaa10f038c0fa505f819a03245c046db80e61a6c82f8c0f014a1bdc37c86d70db61c443818169025615c428c85a918fd421681680bd019a30940e681f4a10706dc0de8c089617146c5855081851a2eba83fc7d50dd53e767ce8b808d5b1ab459f507d81b241ee0238096a0f31f54396502f895a40ba83bc1b5030641ce0528083166b1bd43e986e8940b01d401e809691b31a7459a8a0502c62362837c06320d31a8434f803d007e06ba815c49f20551b8e05286e30dfd415e37c80a4a05701d4815502f8d36250a643c02305112ee68298c26928714cc2d4493b893624e67e28c8c8ec701dc3b146278d3624e449d86271285217682b904d205a0b5c34e869b067e21748178bb897bb03a407687f7181d)) (q (ReplayFast.packedGroup 6 0x2dc34d80b50c821a743288c5719b63f1485685b319a632042b8913386d2279a896cc0503ae43d25eacc0503ae2f5416190f497ab30140eb8c63057e0ae462d8c5d215a2f525d7cc0503ae2ebc885d10b058a0b1c631510b98de0b0c65e4bafa25a30140e581d7225202d4057869d175e31bc61d8cbd19ca442c64182890406091c62c510b91be307c03781b300a2405c05286f70faa1cb438880a906d207fc139828b0e4a40940b54bafa25a30140eb912911be2ebc6358cb71836442c63f8369226644d624d9116a267442c63f81ff11be306c03781b300a2029437b87d50e5a09e430a9116a21702d4057869d0512314e101824718a52ebe60281cb03ae1a6c5d79133227644d489e8c2318c6319462e86b3221544f605a824d21d7091c875510b8756442a89dc8df226d44ce5d788df226644de606824d18212ebe46f8baf0cd6303489b8fc5215144de46f8bcfa15a091c6054baf980a072c8998baf1846091c87b4baf893a44b40d9805100de029489991350df61ee43c986f50fa61ba460281cb03ae237c05a80af0d3a44dc89d86b3175e15c463c828521be0a2c5e78bbea27701bc05a80af0d3a31d414290df05162f3c5dd4baf980a072c0d980b70ce216642cb85190b5e16cc5d78c7d18f610fc89cc5f9082d2ebe46f80b50d421a7c34d90df215a06b44638183048e2eba89bc6a10d3e1a6c6318c6518b61acc2b890df035a2ec40c188c6a26b02dc05a80af0d3a113c234802705120ba2899c49d225a06cc028806f014a1bec3dc8751180a072c0eb8fc503661a6c8869131225632ba898c6b306d20ebc1ca510d8d3a4434616512f8c2a27a2896cc050396075c89488df016a1a7406380c9017e032c6048c2d186e30ec6138bab1866437c8158c25221b30c41b486150ae227a2602d10d180944ae2b886ad8c2a1ab2894d10d03b230165f882551809449e05a80af0d3a07e40ff828917e5449624d905aa1f743ec05251238c2a31d2890c1cf03b630b2886d121221a04f405a8255197640dc61c47c38fae1f0c3345121824e19d41c78352a23b0954671511b851609ca888cc1b039e3022886c13d024e02d433a8c23206e0d4a885c57114c1427684e8c5ca203093412a8c949f5f012c7d7505f877210425eacc3d04c231b25e7c02d030602024cecc83215a316246fc1c92202442c5ea80b7016a1a6c864911b133a444446f499d80e201cc17448dfa192442c0e488df027a309246fd10b0392074c3b181b3015e014434e905f0286237c09e8c2b185a44745e782bf005a03c4052817b0dea05fc3e986e901020a2c148899d1841417e0e48057018e417c05f910d184d447e15f82b5191144765d590ab179d44360af866b039202dc05a869b018e032c6198bab20564434618499d84022674819511ba21607240ea9119827a30da88ad115222f3f146675115816e02d434d849b220a3392889c615199d2f5609e8c22805f00b40178bb121562f52888c49d220a405a887c2c71905443630a90cb187530fe61f82611901442e880815f0cd61d8c5f890c917e63f145fe8615180e442605b80b5220f1a6c882c5f70c85440e2d984c6a203074c3b1867504720d4a87fc49d202d43f68568c80a1f71bec87cc7b90ea143de61290ad184143d612a8cbaa1e70a2c17950f189320292877c499216543b637e82730e631e5439850eb8d3a3104638904780f2411a874c2cf0c8543968728c1ea15b080c85650e783b214a409950e586d2320a3abc7cb0ead438e10182aca1c30b2462d50df80ea1a7414e82849fe73fcc85a50db966a0292868c6f7014941161b480a5208a059a867cc7106d23222864c07912f142fe06b82f2a15b1a7403c829b050d237e09b88dea10b1a3c1b3504d818e02fc6138c210d2e2eaa5e9c36904e52f361b3834c927f038449f499b8d361a740e9903e927f072480180230ec601dc33a9043217e0d4a431c07104e519ae335893f062e4214431876300ee1a8433a81c920a64304864493f8cd60c5c03b88630392400c8298023186905e603b86a10d3e1a7416582f30152035c0bc900301e206c2335c3170ec62f343358bef10c601dc34e81c902f206345e9466b927e0c5c03b86a10cd619d434e899d210a08b48268863039205e40c6833106ca266a842c7630cea008c10087f706a5413635f893e97bb05440a28bca933b01dc350869f0d3a005c025804702f605f40e481b0927f0c5c03b86a10cd619d434d869d10c607240bc818d127e26741988365215924fe18b88630392400c01190530d361a745068bcd0ec601dc33a8315210a24fc61a8bdd209a0d325eec6a10cea0d545ee838f21930d4c4bc82ad01c242fe16580bb04820bec31a84a10ca542160e49003002e008c03b869d02f206343b1828b045a2fbc5e9c13717a541ee16582f2979b085418b80770d4219ac33a869b0d3a218c0e481792006414c0c68023066a2f3410b8c35127e1b144864c358d421a7415882af18270b241444bcd8d3643244ce499b8d8a2a0a4bcc69d12f1237e0a48bec90c70c5c3b186750d361a74431834d069e074c81e4863862e015c3b180770d4219ac33a86710d3a434461a863111be052409e8bcb217e218c5fa48df8ec6015c8688c3500ee1a8433586750ce21a746138bed026e2f3c8458863a15603c41a9817d059602a443182f3055e) (ReplayFast.packedGroup 6 0x29821cbc0ed06d205b2176c0a311be2ebc8649063036602dc05a80510d361a7417681db03b211445ea83b11f8a0e5c39287110faa1bdc23e80a48e4b05a40b580ed06d22fea1d8cbd505da07640ed80a30d361a740bf83b10e4a3f1423ec47d21620da44f789e90c5204f461d472582fe0ec45ea80b5016e2ebc17681db08a2076405188df2192418c0d980a900a2029437b87d50e221cb43b087251f8a2fe4076816d06d204f46164bf997f62ff4506c39308c10ec65ea82ed03b62832176cbaf219202dc05a8bd505da11440eb827105820ec461242ed97aa2ebc80c80a311be432483181b300a2029437b87d50e221d845fc833f03ae09c41768169001e03b45f98fc508c22ff2176c2ed17df2fb40a18c2a85db05fc1768183027a2fba5fcc6fb0f721e4c37b87d50ec21cb43889063036602dc0548bf902d605a40078c7306d232f47e28461195d31ce37d87b90f261bdc3ea876118ea0ba46128c7f1906116c359846b0b2e16cc2d78c7b18fa10fc26c4bf9836602a4057817f17961c945fc8c2d1f8a06040c18caf17be2eec30a804508be11ac04c4bf98d361a741b489ef13d23f145f3c6b322251c9661d8cbd0e4a0da4145816d001a09ca5e5cc75184a31fc64186b303c6165a37fc6ff0149028e46f8baf2192418c0d980b7016a014405181cd039e44ac22891252032029437d87b90ea22f547e2827706d2116466786b3073111661b4869b0d3a116236ccc030ae22ff213bd02519c9028e5d780b7016a2f9c0ed81d908a2028c7e2910708fa04f413b447d980e126c5fe445188a20afc1609107197911468648c75220e1892051c0a317ce076446f8baf2192418c0d980b7016a014405286f70faa1c443968fc5220e0e5c2288167001a03b413c9065180d11465f3839703b6160c1b48bf918590e5e5d790c918e63092051cbe703b22f2c5ea80a304ef0e5c61d40a3975e432488282ed11be418c05480510146126c7e2905a8147060c051816102c61a7480a87251792124c22b845105160a8c66e89cd04ee316423e872f0f961b62882c2e90936320a5e5cbe703b62ebc8648bd5179630fe312911097972f9c0ed8bd502c605fc46f8baf2192418c0d980a9015e014405286f70faa1c443968761141a3f145e58c3b224230c41c9861508ba09dc235807f051602745d54bcb82c605fc0ec82ed11be2ebc86490630302060c09e8bcb174e1a5c8824a0d975e43241768c7505d2320c5068697187d2f9e5f391152232300a88acbe70ae23f14618905b827a2ff25f3cbaf2032432489288df20c606cc02881d722560da415f80a517ce1bdc3ea87110e5a416a80cc0b7016a441c87f911497cf05fc5d790c9224a075c89582bf06d2237c83181b300a2029437b86fb0faa1ee4396875117aa44ec6728c371f8a06040c18ccf17ce2f0c30a9019051609da89dd12b057e0da42b890150d660e540f08fc5221944ae65b8fc50ae232ba892c2e90ae231fa88dc615195d444663a82c119792fe609e913a97df2fe45d3869704ba2fba82dd05b02cd443e285856e97af30940c08bd6a0b7003482d510597e62e9c5f7901903fa446a82dc27305160bb481ac0a9016a0bca80bcbaf2192237c654c66b193342a460f44618c2a1182639cbaf219244fa506cbaf2192309446f8c0f0d421a7c5d981ad03064504318c69b0d6615c44634625857e443a176cbaf05da189442e8c888c4b2ebc86482ed18e2237c6088369016e02d434d869d1f8a32348838c9708b318543578a0c87270afc1b4800f002205b422c827885db2ebc05b80b50d36441417688df175e432434d885d0726448460a8cbd18ea32dc89590b2872718945d790c910ba301417688df0d361a7464c8397072630246128369137226cc30a8c72872f126c3184393839e0bb45d7885d219230143128c9911be418c0d98051014a1bec3dc8751072e1acc8888c7f06d20e4a1cbc8df175e4324831885d180a06cc02880a50df61ee43a88625072d326646f8baf2192418c0d98051187643940e78ce5202e029437d87b90ea20e4a312c8df175e0bb442e83ad0c4931ce3599117039e416a318d125093a18c261cc28d120118c60e791168c4b432434d9121182a32f463a8cb7216618542b886238d8a2cfa176cbaf016e02d434d8c990c8221741768623075632f43248cba8c4732645d780b70d3602d4320885d05da432460286250c462ebc1318ca9068640d2311c8df175e432483181b300a2188c05286fb0f721d4413181df072e0e4c310831706d231cc1a186308c4b2ebc1318c388c471a6c311862515090bb65d780b70d3602d464c864110ba432434e82ed05c62a244da8a8104de320c63a86b3228331fc89fc1d9076304f45f942ed975e432405b869b016a3264320885d180a237c0d980510762418c34d869d05da2a244da8a810c52439465e43b187620eac5d78c39987244f609e8bfaa27732dc0ec8bfaa2531bd40525109a05632ba84ec3ab06d223ca64ccbd50ca930e61a18c98980b447c15c8c7497ab44245d7cc39213a30140e58c391846031c46f8c0d00de2f540d98051225231ac84780a50dea1f4c3b680b70d3602d45d786410c8a19446368c670b6610b4263512d9f8a124c6674c39987244a488e4c958192032c6138651186530e68968baf180a072c46f824d048e095461c8c1d192a))) (q (q (ReplayFast.packedGroup 6 0x33940b090c908b231fa0b0c1650142339424d806f037e014416380a50dee1f543968c6b02c231fc30a836903fe09e20b0c0a118d60594672849b00de06fc02882c7014a0584229c24d1925058603c86f70faa1b5437a87d30dd2028403780510d3a0b2486f828505122f0c14581f9005a0e54040845302c2004a4e6c0ad05f51fbe03d87ee902f0eec06b848e8fdf127c07280ba8ea309c465e40a19f8a02821cac02d010902862b880a118a605942b88cd5072a31e405082b321fe070403780510c960164052464b8d660da40e086fb0f721d441cc439582ca43fc03781c101420acc02885710592323406480b112f2319466a82d3195e1acc1ca85eb19a50e5605286fd0f2a1eec325862e814302840b2857119aa43fc0e0806f00b601444e68c790582283c40b8caf072a031c06487ef1861205e63c869b0d3a0da43598817017603946154a0f894202824e6c57105d902860b2857121fe0704037805b00a2332c06580a10566029437d87b90ea2273463c8a0f18a732bc16b82cd0dbd283e055857118a633524e6c0b112f20b2436f40a18ae2332c065816519aa43fc0e0806f00a202841768c7905820e5605286fb0f721d441ca43ad99961a6c34e8c310b6627ea1cac05b0d361a744e682c103821a6c34e83690d6644c440b8395186202ec07083ad19190bb634e82ec814315c40b2805b0d361a7405680a118f2283c1d4912a941f15c466a8ccb06d21acc329869b0d3a283c32682fb1919314e0e082c10ae244c40fa8c30814302cc2b8869d014105960b28c53059e0b646498c95849a31aa629c4af02ca441c88e8c6a96171a744bc8b0a985f032405f8bb482cb059416c82cf0ae23f1436f4bef8eda130a36fcc8d072f093463241658ae2016c34d869d02ca0e5c25286410dbe27321cbc05b0d3e1a6c257864117de01ec233839708d12fbe34d816517dd271e2d988108fdf410c64643978776271c05d41658ae2059402d86a10d361a741cb84a50c82194423e86df18f2323461580bb00ea2efc156828f0fdd30ae6468c790d421a7407180d9186230865df82ad175f0a3c84e447d8d421a7403c8285051202ec101847c872f016c34f869b072e01ec255846708d202ec32083bb138f237c24743978ae212bc8838c6504aa334a176c079014325e41448203014105960b282ed05b62ebc65b42ed80b61a6c34e8baf075232da0b2c16302ca01bc02882ed138e12cc61082b3059e0b6c16a839718ea43bc64480bf005a0a3c86d80809843271c252805b0d36190461086df80f61b7c2334c218d360bb45f7c57100b61a744e6c3a9195d271e17689c705b644aa4e3c9cd00f612ac233869f08d20eec4e3848e939b0bb42b8805b0d361a744e68cae975f1a741b48c7f00f225e416a8b0b8512314c6354aa18bd212bc32149cd85b60ea24e3c05b0d36190405d88df81ae196a36fc4d301750bb62b8869d06d2449403c897905aa0a2410182ed014111f606c82b085db1a74051c07905aa0a2401384ab08d1028663282471891016e34d80b5016e237c05180c9017e032c02d8c111752306481590cb202d016e5d780b7016a1a7405081cd039e3f14176910708fa016c65b8ccf19ca0da4897405b88fa0bb47e280a1039a1a6c34e86df13d227bc02d86b32235016e34d82ed0d3a1b7c4f7805b1387277c2c489e680b72ebc17680a1039602d405b80a30196441c66e81cf0d3a19cc29a843f00b626fa36fc47d016a02dc5d7910705da3f1405081cf039a072c339836917f632f465786150dbe14d45858cb48dbf02840e680b5016e2ebc05180cb220e11f41b48cbd017e3f146578615177632c417680a9087e2a8426c8481195a109c65d447d816a02dc5d780a30196441c17680a1039e07340e590c90d3631d45f98c7f190631ec359847d161e146c63e843f154a10441dc8c77084e320223ec0b5016e2ebc05180cb220e432464180a1039a31d40e78c7f0d66072c63d82ed0d3619cc29a843f00b62a92176c0a3017e032c05b8fc50142073c0e681cb175e432405a869b0d3a19cc895912505da0da4883827708fa333c35986df0a6a333428d89e48dbf02840e780b5016e2ebc05180bf0196441c13b81cd22563f1423e8ccf0d662efc66590c9224a0da4054869b0d3a10fc4e384d9090233042138cd288fb02840e780b5016e2ebc05180bf0196441c13b90c9224a0734895836903960bb42b8861508fa051466f447d8146032c0e78cd7017e2f0c05b80a90d3a10fc4e184d9090233142138ce2872f32dc6588bbb0ae24422176c6d9174e40ac5ff40a18146031c5d780a1067e075c5f740a18146031c05f8bab019630cc8158c31175e432461282ed1876185434e8c2d01420da41db89e9185e114c24089cc8143028c06380bf1756032c619902b18622ebc8648c2505da30ec30a80c9184e028446f90630d421a7c33a8c2d221a0da461b81d917da03b41cb904d184206ac10082a3008e40cc1a6439780a200c40fe86df04f10bb605180c7016e02d434d8c950c81028e5d780b7016a028c7e29107202d028e46f8baf2192418c0d980b7016a014405182ed039607340e784512032029437b86fb0faa1ee4388872d0ec21e4c8838fc50d3611f41cb8bf901da05b41b48bd5996e1c963568cae872f301c1cb8cbc88fb1a6c63a8c7f19061acc2cb83b18da2) (ReplayFast.packedGroup 6 0x1bec3dc87930b06001c86480a10d361a7486f86b313de165c1b485b3184920c623788308d5b001c165805b0d361a741d486ac97ab001c02d869b059631424e1c69b0d3a270c4f746ad8d5a12b417646ad800e432425780a10d361ab463a87511f8a12b45ea46ad800e43242578c3f00de014405286fb0f721e4c25980a10d361a7466485b10a860da44f489ef0c42194c4f54543895a31fa176c1bf038232da003c05b0d361a7481f8006846f124411b89be800f001c176805b0a8632dc832902f2279150e00382ed19620394050805b0d36150c55287511f8a32bc5f380bb05921ab25f3c07922462112552c69b059e432a2a1c00705da0e4e2508cb085db001c02d869b05da12442d2839321fe44d4672439389221a6c16786411f8a194466b849919950bb665a80070142016c34d869d21de336c1768c6b18ce31bc35980e513de212405d836921c10bb60df806f00a2001c8778cdb2216029437d87b90f26028434d869d1f8a0e4c176836913d22f9c4f742ed9f8a016c552854305d20b241764aa599ae31fc0728c6c8a8706fc66d80a100b619c434d86b3220a21242cb8519206602ec1648c7b0a86106c89c454381421a6c552843f18fa3f7c2a18b42a067057c350869f01ca035c0709033186606b487bc1830c6143d633883b5133b17e420c4393837e01bc02880a50dee1f543b0872d0e22028434e8cdd133a4054072836903fe0e4c22d880f02d609cc235807f02fe0a2c04e8bc899b71a6c16786410ca2336c63350ef800e028434d869d095e128466b8c6719ba1acc4f7836918f642b41238c4ca1630da463bc6b113dd2c2e3ea8760800f001c02d869b16161692636c079059202ea62bc07b08cd2c2e2568007937e001c87a8c62937f12548964007837e001c050806f00b6014434d869d137e442c05286fb0f721e4c5858c6b18de1acc4f788490b2e0da42d98c5b18460b2407080ba961701bc0df8051014a01745854bc78a5604ca585cfc50dee1f543b08711037e0284037869b0d3a2c2c5e3836913de05ac0bf8c5708c2443262bc05b19be437a5e3cfc50df61ee43c986f70faa1d840df80a100de016c34d899d21621acc2cb8aa50b562f1c16482ed2212116c25e8b40978f0ba463e845b087611b463b4b0b8dee1f5438886f50fa61db40df80a100de016c007816d02d2091c1b4817f133a337c87749bf837e0284037805b00a21a6c34e82cf0c82190c7e2864522122c2c5e38c6b18da316c21682bf06d202944f789bf0dea102c3e989df0eda16242634bc7837e0284037805b00a21a7416180a50dee1f543b08c57085a334c640845b08de0da45e3880f01ae02ea62bc051014a1bd43e9876d098609541238cd318ae11bc4598bc6961706fc0378051001e2c2c6358c6d085a316c87b82bf0149442634e8079050a43f617880baa1ef0284037805b0dea1bdc3e987d50eda1c448818169184605fc66fc0e103dd2c2e0df806f00a20b0c05286f704aa091c3ea8cd318ae1c44396839321f9001e050806f00a21a6c05980b909222c2c65b81c11f8a12bc657910b0ea2029437a86f70fa61f54374876119be001c87b86ad8d5a31d287bc69d08a60a145dd828b08de021266fc46108b631d4237845317752c2e24880a100de014434d869d037e12bc88580a50dee1bec3ea87b90ec21e4c7e290f71616332466f910906d211844f7910d8d66333a884c4b30d3e1a6c85886b30b2e12dc22d8ad305d2114c24550b1999e31fc22d845308de2f0a66fc051014212bc248806f037e442c0528cc900b61bdc3ea87110df61ee43c990f7161610ac20d86f90f961c8c1da800f002205b41b48cdf0a3210542f4823a99bf06fc24880b901661a740b09105180631fc66f82890a5642c2664c6f70faa1cb438881bf00de40544ce8393199143de0df849118d616c46374b0b9f8a1bec3dc87930dee1f543b081bf0922028487b8cc9161616c635985b10b2d2c2e24880b9016602840378b0a99931bdc3ea87610e2206fc24880ad016602840379015133a116c1b4846b08da11bc0b58cc9179205fc024809896172c2c667846118fd44163598598a1ef1bdc3ea87110dea1f4c3b681bf092202b4050806f00b6003c0b68169048e0da40bf899d03da43be34d90f703c62cb45938621098d437e050869d19ca30ec4ce85b3226542c60118132a13b02b40fa4acf88de2b3a5ebc133037e02e4059806f0d3a008c07480ef051205b40b4836917ad420e34d82db2105419634d8cb11f2230b282dc15f036a189c1a48c2ca09b01ec2345041859602ea819cbc108a631ea815c2d92105409616c9106a0330eac4d950178d36016c24885a482c306fc037816099b71a6c320865104aa336a671c0ad01720bca634c05b0d3640bc2568bf10b52149c0a28c68998b32440a28bf4997b02e42d240a1814232d602d8ca38d363ff24cecc8300f225e463782471339314e02d816494070ae41618c5c88fb1a6c16a864108fa196a0b2c69b21490586076906c81433f140b280a119ca016c6678161017a031c06480bf019630dc6498bc319ae410c03a8cb708a631fc30a836914060b2c615c4a10175280e6728c6b140617ac6714a038ce21a742fc8a0288a70b2486f41618142333c0b08cb708a631ac42e833f2086328c0aa8c3688a702842298a0f80b641020b0c1650142)) (q (ReplayFast.packedGroup 6 0x5f401180f104823f142f490c90c4a001c05080cb092219ac0288409129201c405286fd0f2a1eec4228615222e334c35986470c5d252625986530d36320c63f8c810d66191c2168abe9287001c25680a10c3e442c05c80b300b61a74018893b8ec605f401180f105123f14003866b1062211430a893997fa04dc5f04845980e04dc5f4483180ae428a018c0cb092202e405980070cd6014434e8c1f1f8a42a460b90ad08a60a140398c0b17520a2c052803108de2cd404246298c2a2fca30fc4af204a001c33a83530ec6252223ec69f00ee01d403d8ba9091620c460b44518586316a1c9c077207605f407880bb01ae03840d842e9894a2a9211bc00700b61a7460a8c7500ee321c0be40a18386071c60187631835001e02c8007046e0284174827110ba117c126909085d30e4c050c237000e028434d869d05d211f487f845f08a2187c1b489e913de18a46728f9118761ab61d589aa8c3f08dc23e90ff202e32da23ec2370922409402d867508fa187c64a86ac8c3f08dc356824d211d16c614788f888fb40bc1a942e9846e001c17490ff08be118424d9017222d1186641807912f240e2228c23721fe114480b8cd688bf24ec64b42e9846e001c02d845f05d212646298c7e88bf124423e4237800e16c411b885d10890e4e02d8dea846f16c42288007014201bc02d8051141a187c8648c05014a1bdc3ea87110e5a1d8449c8393046e32c43a88fc5195e2f9c30a846108be003c008846b02d209d40bf828b051e2eec06c809c846f3014506806f0d3a0da4407816d02d608dc00680eb01da05fc139828b051e0a347e2894317f2336c817872492872fa45e48c590096250a11bc69b0d3a27bc4f48657046e33721c9c93908a2283403780510b62001c30f90c9180a029437d87b90f26028402d869b190631d41c98b390b521c943598655190219245a04b399906028428c8c51220a1c9249cc451141a01bc02885b1000e187c8648c05014a1bdc3ea872d0e222ce45e0893919612f062288007014201bc34e8369101e05b40b5800d01d605fc139828b051e0a3449c8be31782313463e804b015a025a59cd0c918f624e625290248c3f16c482d8939000e028459c8c6f18d2187c6354b39849a16c24a1c0d9012d24e62288a0d0b62001c59c911f1272416c0378051014a1bdc3ea872d0e2216c4050869d06d2203c0b6816b001a05fc139828b051e0a341268942967312bc2d8800720662cea506c1bf036a41941764943976241f461e49398b6211441268c668b63001c2d88451000e323c050806f00a232240df86ad192e0b1c05286f70faa1c4439687611272250c8648a0d18e1250e2508c89192e02846628c930c3f1acc32a869b167e19c45a0861f0bf22ce2356c451000e323c2528c890142016c34d869d08fa33148678c77192511462288497092626fc629901488a3001c228885d0d5a2116131824d21263182356c00708a216c642e8cb488a312cc00389430cae028402d869b0d3a11442d8902b21922114356864d199227ac392836918a216a2356c9432056432461f806f00a2028425980070cae114442281bf014a1bdc3ea872d0e22057c356502b88a2416c4a184510966001c32b80a1205633241268c6918d540ae4a1903908a116c622884b3000e250c32b80a12056432461f8845037e16c2422c75118ea19347e288448b6301bc02880a50df61ee43c986f70faa1cb438890c90966001c4a186570142057c25687250b621ab664190e50d5940ae228905b0142250c25980070cae12b41268c6f18d6332634d864d0d662d02228c4b3000e250c32b80a10d36322464b84511f8a01e44bc8c8d2056331464986b31992420a662c05b0d3616a429985271989420e0df806f00a20b1c05286fd0f2a1eec37d87b90f261bdc3ea87611286028488286b30a32165c31784bd21ea116a815c00700f225e462e826d017243aa664cb3f0c3e2d024a1c4b3000e250c2579082928712cc0038943095e31f24a1c05b0d3612bc66481bf037a250a664ccc92056416e1268c62a05712cc003865b205540ce02d847ca05701bc0288cc90572029437b87d50e5a1c4481583690d5940ae34d8cc9095e190416a8b3a9993001c2579025196b440462e4c7d8d3640aa59dc24d18b52116657861516751ab6050806f0d3a05b44f5800d05ce09ca228c69b0d3a433c64b89e913de08de31089ea800f028402d869b000e43241658451092208dc88390ff18fa1d4435680e501762124314884498fb43fc05090170e491ab634d85a519ad114600382cb00b61a6c34e83a908a2001c16590c90142016c1c99107196a31f43568cc8996b32c43a880e50fde32d405d46ad8d3a0da466d880f0d59332634d8c8318ea31ec35980e5109202ea1c9c4ad095e2f5466483930e4a336e34d869d06d21acc4f74cc9895e128466e4bd5894231ea356c0bb01ca3372228c00700b61a6c3568451037e06f482d904312870bb44a18bfa88a32f54356800700b611448128c7d194632da65acbe7195d31f686480a100b61a6c2d2872498a314cc2938bf3028a31f2392c69d18fe33947e28369225e333a228c06f00a21ab400382cb08a2029486480a10d3632d46288c750ea23f143924cb58d5a40940034c518d5a001c16590c90142057c02d869b0d3a314407080bb101e212435990e498a3) (ReplayFast.packedGroup 6 0x29437b87d50e221cb4139828b051e0a345bc8b8300ea011c02d905d01aa2dec04b80eb02fe059a02dc3690d36429402d400f801e3074606800716fe09240b68c0a875b32c465786a10d3e2eec24581ad08de060c454400f801e32ec6318007171e0924622816d80823f22018c03d1f91003e33a8353006205b466a8007172a003c05a80af0d3a072c0ec8ccf0d660eb41b4847d18f10eb66678007172a0eb42598f9c82db19d41a98031001e02a405a80af0d3a072c0ec816d0c3e11048378467003200f4144827688cf02a403242778d3a192c1b482770e4a336c4408467187509de34e857104ee30dc5e1861503062212335c61504ed192e6418bb3184a43dc63f461f800e1a8434f8ba11f262e6c5c08cdb170e114c0d68397a1ee2de20b6c00f03b2072c018816d072d11462b88cdb08a105b605b80a9026205b21cbc0070d362e847c98b9b172e2e0435985b3165905b6338806100362672018c06f001e02dc05a86750d360ba4320864500623194669805505860d4c66581b3016e072c0ec8c3102da333c4df80a50dea1f4c3b691030836107c2148cc1199a0ee42958410806319d41a9800f016a0ba405480af0d3a072c0ec8031215a114c144801900c201bc0038b8516f22e6c5cb8b81005e2e0c02a82c3093211bc1cb44698d3a2f0c61b8cd7030611bc43f405b800e1a747c98b9b172e2e042d989e68063016c00781d905d21a7c0e580b5016e1a6c32185e9036602a4098861f2046122c018846918d60da42b889c28c3f001c7c98b9b170e0da44e1403180aa01bc34f848b08d20da40ff823b0e4e1c8c3ca87cb0e2a1cbc879803088d331ec6128bb3224a31fc2d98ace872f00d483b400f801e001c30f8b7e801f003c003861f171d003e03784690d3a003c03c82c9050a0a2c22990ad037e18a430f8007072e2e52314c0e51855187e00780790d3a0b2423ec47d05110e5e0038ba109362e1402a83968b3303942a1c4a3017511f606e846088d3003c25782c90d3644243204461803201821cbc007170a2e5c5c18b79058600d423780c505db436c042400f801e0bb43148c1485db06fc0de82ed205e2fea138c007171e44ac23e844100ca00fc01e90692112230a11bc46103d9003e33a8353001e09c418b839701ba07d40078271062e40bc1cb80dd00b611a46578c2d22561d4430a847d088241bc11b88c303062eea23eccb7185a32c42d98b2688d340bc18b906306d211a422c8c651862445c02a90ff0d660eb43258441014a08dc0608bbe88d30da481780dd0d3a30ec13b8451088241bc11b888108cf060c5e4445188a23392230d06900c111462288cdc862f326418b44518d3a0da466d89e70b6630ea1cbc0070d3a2e3c5ca8ba106d218544f4902f1f2509c686e8270872715c4003869b0d3a42c45c7427185d20b3c003869f04e20c5c60b8b7f1832302406e84af017640bc03a847d1836122c22a85b3106509c6167800f000e12bc81782711736037405d8015000e01845cd427185d240bc16780070d3a09c47c9912b0ae203741b48ccb1862271c05d427185d20b3c003827106d22e3c6588c2d01ba16cc42180ba84e30ba416780070d3a203c4f389c3017614ac06e8b990b562e5a0b6cccb019e30c2017c0071702033c5cb400f801e001c5c38fa120d23e8a007cc7902da320c24d8c5b00aa001c5c380dd181e016c8318c25005e003c05280c120462eca11bc03d1f2d003e81786fb0f721e4c37b87d50e22320c24d8007170e037463f8571179605a40078c72805f309463c8c830936316c02a805b005e02940678bd4805f320c2a186fb0f721e4c37b87d50e22126c63a86b30ae200bc2cc416d800e2e1c06e869b059e12bc32180bb002a0074031840b0265028601e902680b7016c15f82bd18c5016e2288c74806309cc00681ff02da31942b88c6a805f14645eb40079f8a00bc02d869b0d3a40f4003866b006200bc05082d305b611a413882370c2a0e5a050c69d00b640c40174031941e00be003802f2186305434e807700b605f4078813717bd00be7e2861f005e432449d869d00ee016c0be80f10ec624e430f802f219224ec34e807700b605f407880310ec6001c3358469000e19ac86480570142185485140a184ce33a2017c031000e016c34d869d08ce01dc3b1817d01e200bc0e180a1095a16a42938bdd180100be01886df0c3e442c0188467102e09b4017845f09361182017d0af051601cc34e807700b605f4078903b02fe0e4c3b18051014a1bd43e986e910620934017808117620a7c84c483197ea04dc5ec481790622522314c1c3014240bc5f546258c52301a234cc8d18e2185464b4467800e44da1c9c05b018e03245dc8c2e846f2cec6384031800e19ac30f80310ea208dc30a90b2846f00c411b82c918e900c630f805b0d3e00c442290c905960e4c312893b096601ec2338469102e4102422cfc50c3e00c402d8943108a0e4a4a4cc6f04aa33a2422c2c90d3a01dc02d817d01e21d8c422893910631a7403b805b02fa03c43b180070cd6185441848458d3a01dc02d817d01e21d8c4224943800e30345e7893a87271a8434f869d072524ee0038ca88c4b001c335805b1832307c3f790a88063001c01880b90166187c02d869d1276128460c4031817202cc30f800700b61a7425680a11286432431280310ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x190a0b2c04100c9018e00c806282c332241278cba80b7001c0b08397039e016c5ca80eb81b607d202dc06f037e003c02d81610d360e5c7c88657039e03ac1398165050e08dc34d8f91000e2e5c32682dd01aa073c0fa42dd800e2e5c34f869b0d3a2de4245846f139e0e44572428785ba0a1a139c00f00b605841cb847d0d363e4432b81cf01d6165c11bc0db046d03ae50181bf00de325c6378cdd00aa124c06880a50dee1f54388872d01d6001c16e8ba081d7001c5d080db037e01bc64190e503fe09cc145828f1792281482e817f01d62fa2143c079000e1a745c280550e720a2c1438203213d165e003869d170e2e5c1b4861514110e5e0b0805b001e001c2cb8b9519aa333c35982dd000e2e5483383968b2f0584007864b0b2d0b7606d80790d3a419c16e80608c9719d41a981cb0c9619ae06a81f48c97425437d4597801e016c0b085970cea18c4325908703960d4a318c007170e3e4c66d8b9a8b2f001c33a8ba101b60d4c22fc1cb03e90e5e6248c8d0d421a6c34e8c7905520da461c416580f2001c34e8b8901b6419c0b282dd803200f461a828682cb001c0308b8882c3016c0078a030cea05840b28c65191a30c402a83ab019a1ab425a8cce82cb05840b281d9216d0596007805b02ca0e5c62e8c2708be325c64980550b2d0a1634e89ab0cd626ca0b0c00f00b6280c0df806f0d3605846328c8d19aa30c402a83ab019a0b743568ccf0c620a142d246ad800e2e546188cd5037e01bc350869f0d361a7487f86b3014a29844dc86f502c61f4c44f871d20d206b40f580d30b6616bc6658fab19990b766468c310756001c5ca8cd50d361a7416e8c7907260da403a80d3136626e422b80bb0c42128c32b89b482c3003c02d86df02c2328c1cb428580aa01e434e80b909460a14145829f0dc2090c62646318d3632f437d4397801e016c1cb80a1000e1a6c5d08b811f262e6c1d586b314c10e5e350869f0d3606b437d80ab072e0eac39786ad00aa20ac3598c6a872f1a8434f81ad072e30ec61b863120b24222397c69b07561ab424d859717861c9e0c186af113d1ab66728bc90ae2060c4484397800e2e845c08397173505865018c5d184e117c64b80550b2e324c356869b176a030437d80b90b5214640b0902f17e91bee03c86a10d3a41241424597940606fc037869b0ae21acc53081e903ce165c05290d30f251b7e65181648c831b0c44f45b1800e1a745d08b87170218541b4901888fb31c422c8c9680b71bec350800f00b601e416a869d050a0a2410182b108fa035401380190d3619cc05b81cb039e190436f85b10cb63eb429a8f8a8df71a84007805b00f20b5434e82850512080c158847d01aa164625780ba88fb016c34e82d500f20a24101800f08fa31946468243189111f6007805b00f20b5434e82890406006434d8591015202dc32086df08fa16c236fc019000e11f45c445918d4201e416a869d050a0a2410182b10032001c2c884b10176034c2d88b888b23164481385b1800e427c5c24591800e1a6c34e8b89184e324c06985710176129464785b314aa279c1c88b2c80b7003c02d8c652136323202dc05b0b22072c85b459180b619d40b284b583b20d4a23ed06b0cb5016e0078a03037e01bc003805b172a319463c805503fe0da423e86df18f232340038b950d421a7c34d869d055a2efc14780c311f209cc480872d0faa1bdc0528591199e3e44665848b11ee12d423988f5087a330223ecc7906d2323434d8c310756429422bc69d13561a6c4dc8ccf0b0e26b21c9cc79191a1a8434e8c2080b7003c34d805b0df63e44393872f08ae1b7c34d8f91000e0e4c5cd445786d2003c50181bf00de1a8434e82ad0b6211f414780c311f21fb447e857108ae31ac05281ff21d916c6003869d1f2616c45bc472f86d2038c34d8f91000e1a8434e86731712324c2b8880f20ce0aa462088f905222ed401e809b20ba018c7c68fad1ff22f646458c9109e62752393c007170e038c11b46fb80b6129434d85a502c91ab600380a11711119e37d80a482cb003c0b280a10d421a7c34e82ad035a119c1b486ad0e4e15c461b8baf17851c9e34e89ab11f20eac1478baa8d5b1a746138bb51926060c2b8888088cf31c45d98c2518fe060c1d5857111210596003869d170e2e245c08f9306d21ab202dc00f00b6059462d836908ce1b7c62e8c5b18ce1a8434f869d055a122c5d8846f051e23da233c16518b60da40078c5d0d361a7461183ab135615c48528c6a82cb003c02d846702ca192a392c4932119192e32586df807a3e82075c0eb02cd192e350869f0d3a0ab4245864b06d211f436f8c8f19ae0a3c2b888f888fb1a84156869d176a2f0c2b8847d11f11b7e34e846f11ee272414785711925192e35082ad18e22ecc63f8c7b0ae211bc48a847da0ce2362233c00f00b6280c34d8467214a01540df806f08d20da40ff864b0dee1f543968273051611f2325c64b191e30cc66b80cd21e1192e24980a501a2033c613447d807a034c03a869f140a026c837843d090d11a66388c2518fe31ec1d585710b662952233c6a1001e1a7c34d848b035a429435082ad0d3a119c1b484690ae222044e489e7135623e403f81e51755119e6388bb3184a31fc63d846f075616cc515405b940606fc0378007170a2e5c5c38b8900aa0344249836903fe) (ReplayFast.packedGroup 6 0xcd6342833488cb01ec232428980f20a22140c07905010a0e03c82828c4f1a6c35e437b8d3a0dea312c69b0d6d188e34d86ba8a231a0c288409980ea026204bc075012d027603a809c8bc31a042f045e78d02179a2f2c6810bc9145e34185168a271a0c289450f8d06143a28ac6830a290cc63428330866f1a1419b432f8d0a0cba1c0c69d07010df634e837c86f31a741bc462180ee3dfa0bbc07702ed05d603b817482f701dc0bd4011889e00421c9c0790725187e3428fb88b630f047d9459780823e5a23ec0431f3d11a60038b9a88b3001c5cc4457800e2e5a229c00717290eb60038b92872f001c5c64317800e2e22174c007170d0b760038b84850f001c5c14285800e2e0213bc00716f907e60038b7a83cf001c5bf41a9800e2e7a0bec19b02f9069e3a0818d8f7e1cd20bec0d503dd05e60d486a7034d05861c482a8814b158c34a40318b1a162c87d83988023003c4cd869d001e0b3434d867500220d3c0eb83a88023003c82182cd00e61a6c34e83410752189c05780a903b600440b0869d001e0b3434d83a9015200c481180a482d3133c24340a58d3a003c166869b075202a405282f2806300c4007869d059a1a6c1d481db000e3e4c0bc40318022003c34e82cd0d360ea40ed80a9015e410c1a0862700e600c40b0d0ad08a640b41c9828b003201840038b7f17023e4c5c18b7901da00d40c180c1010205a437487d30e1d00c634e800f059a1a6c1d480a920860d0431380af00620bcc81180a58d4205b41574031800e2e145c382bd0c2a00c45d04011801e1a74166869b0752076c05b90430682189c0b08bf117d62fb48938c030db21264052801102f3188c52d40a5801e0d0434e82cd0d360ea40ed8beb0db2410c5f686a10d3e114c0d68ba70306224436288c6802301cc34d8bf30c4a0af4174864317fe17a406790210475003e008800f00ee001c34e8179039205f400b8fa1172a2e3c03981c9207606340bf90530ec6001c34d8b8916fa42845bc8b7b0572014c0e1803303ce020437587d50dee1c940528b9709323e445cd41e7800e0a2c14790af170d05e6007800703ce004413b90c9001e05e43b1800717122df45c083ab03f204d45bd41f9800e2e1c5c486a10d3642ac0788b79055a400c14781d512221ac45cd41e7971e05e60bc82dd0d421a7c030902701520a120bcc0f1219a400a008c00f127e003c0038317001e07e4008402f804a0ffa008c277059643240078763000e1a6c5ca8b8116fa2e1c03981b900a60afc1438ba10936185400880e5005e2e6c35982fb150a191431687bb0f2a1bf40f380a4805f01dc0ea85988023001c8648b870c2a126c15f876316fa014c5c081b900e60b2c5cb802f014a1bdc3ea872d0ec205e41458275002207f422e8b8308de22cc5bc43938d3a304a18bc1f9171d0b7601f80770d421a7c34e90d6850b06c481d4277801e1d8c85b41f981ba01dc350869f0d3a01848118017007e43520b0c05300aa2fc2018c07300aa001c34e82cf05d22e5c0178493014a1be43e58723006208ec0fc81ff05122e1a018c2cf0d362a82007c00f219200c41438316806305840078031050a32240038b8f01b6432463a8caf0d421a7c8338061188a0aa401f803d20d2010c1468bdf177609dc6564285800e2e3c06d828482c300c40b080db00c241a40f8416182c200c400790c9050e001c5c48b950d362e843188f910cae165a13bc48d030a11c442f41618062003c86486a101c20b7413b839320ce0584070907a8727001c5ca8459174109de01880e1001e43240038b872046003c018800721922e1c83380e105961a8413b4285a046038416590c90d42419c13bc2af05e509c60e580ba8063003c86480070d4200c41388b8f195e322463a82870ea2185413b80df050a019401f8041007a41a415488d921122192142c00708822e3a13bc271195e003c8648c75050e1d4430a8c2d000e2e3c05083ac84e72cb43628a5484e300c400790c9000e1a6c34e8271172a32346188c7907260eac1b489b91366115c1398cd50c4219544da4273807a12c41398c7c84e3003c018827105ba0a141cb836904ee09ca228c20104610e5e06f90c918e2320c61283ab08821fd461286a10d3e1a6c0d6872717650a16007803104e2432416e839706d209dc14280610d3602a405685a4872f195c34d8c711906309463d83ab0c9a1abc544428588d211441b48c93186e0eac14242778d3e1a7401f803d20d2010c844848d1102221422a887e84e7037c0304271a192001c5c482870b6100c6003803104e22e3c1cb8271001e0b740038273171d09c6018800704e22e541cb8271000e2e5400782dd04e509c6007803105ba09c413b83978946037434f844100ca00f4021848d09b109de00782dd04e209ce329827284e343240038ba108b22e1a018c00f2192001c0188b8f195e31d406e82870ea218541384031801e432413b8ccf18f20da41cb8cd50d66003c8648c791862001c5ca86a10d3e1a6c018816d177e06b41578c4903060a444344397800e2e5406e8ccf18621a741748ccb0b66018401f803d20d242244414277801e0b7430f90c90d421a7c01881ad04ed0b760078287895e4092139c6a102da037416590c905ee058681182ae80b701e47c1400f801e016c6068c11049e307202dc05b001e0584631423785aa)) (q (ReplayFast.packedGroup 6 0x91c6c74bd38d4a2f4a624c30b188b0e141bd4bc783a22f1a620c121023630ce2be850e8ff300f461947318086407238acfb708251bbe257841282cf3ae41268eb4801b02dc84e400587761192001c369051e00140b38003001a1fe2002c7150e261cc43778737000a020261fc3871f091fe615a87f8987b06f4076812a987713b461cc3c90cf930de15e823a986b070c0954c3381a60192618c6df0f1930be35d873a985b04cc1a94c2b8d921b1c3658a68984f090400f80ba984b18cc3124c2389ce19f23aac7550899308601f8066983f0f5460ec5c10ba92f6632f866117b12df60e68b7c983717142f04c198dea1e9a550c5c11542185a60bc30902220cd260ac5c10f3e1aec30b4c13871a02541564c1187ba0fb4014402f802e00ba607c049013d283e2e085d7141e1ea218ec1030639303603a80791817089c1574c0997662052603cf311bd20a3c79a4c05871e1e3a42ac8551b7611b46db485588de11c473e484990aa210c2c4884890ab16142c68854980719dc2f14c018dee13d25ffce171c12060c6d24bbf977e1d0a5fec6830d512fee2eb8bf98d7a1d025face0f030636723e0c0a70f812fce319865497e317042eb4bc380f22f0c5f88183030a384a5f8cbc300ea01e46d081811b912fbe22a861697db18242eb4beb8b8209bc30c4be988aa15ca5f3c5511fcd20162b08fde8fcb1f94083810510091f963ee81090fc92f8e270853f09ed2f867088d0504aa38925efc5c104de115430d4bdd89c615440848bd989ee2f5e18d8bd58e221dfa3ecc075003a005403b87d902f12f4e47a82ae979f1af42ea4bcb84322b3a5e4c26f02c63a5a5e1c07500f201dc6df8e87030e381a5e0c47109f12efe37b84f697771b243f348278d92209a5dcc8290da2213a5dac6d110212ece3648810976306146e84baf85a208241204bab859640425d4c20f042219f25d3c67d04223efa5d0c26704c63c6a066c0c3019a33ba5cfc0e1039a02ea5cdc0e1039e02ea5ccc4af082d2e5e1018280972b00945bc8f7d0239098e1318d7104a23c32131c2650496098c6b04b938cb22dde5c98b770d821b145434b7796ee1b3c5454b938d8e1afc3658a88971f100c0144b8d8b82176a5c4c04f0f492e1e237846d1b512e166d781451b2d2e0e25786249703149c1e286250be2104a5bfc57108b51fe614787f88e671ae43994863809604823fcc0810de2218a3f8c7f10da21fe25bec07905a602ea5bdc04f00512de62e5867c80c702e4056806304812d062938b3b895a105a59cc30307160cc259ac3650d310bf606b809a85eb0bf405582f4964f15fc04a81b0959f16fc2eb417589c214e427b412581e205d208fc125002e047a552c36506992a862ea8a5b8e461eca200c5c90442178a1fbc3f700361002507c7110631283633c85e494130c147df4a05844e0cd2501c3e913df139c28943bd8cee178c2f0804f077a0fe24f4c4e70a21273e181833293930fbc2f249c78b9200a24e1c5c90b8e00a24dfc2ef21f926761c286a8933718ec05d4979822e0cd24a4c10b0315250e36a878c927f0c041b8493b84060a0a49cc5c10c3524562718578920301d406a80ba91fb005c11648f98d4e121a47bc3b9087610422a1c04901310e661b48398838f071c0de8542838f071c72c81c51d39071e0e181bf038e396a2a1c1c1037e39e2071c1cf01c6150a47ac6850d0208ca46ccdcf08e63b12461c2cf0ca2129431f48b383a203dc0ba48a9818a00dc2398084910b112c03448818ca2136a43fc5f10cf921a62e7867c90cb02d40fa485f8afa1aa2152c2a50d51211619e8833878a0f0c33e4831833607c2415c071057e411240bc38b065d1fd61df83f88fdb128420947d9824215f40d647d7887e105a3eac6390c491f4e16682f28f9f0c0c19747cb895a10623e4c4950e391f1e0eb80ba8f83005403047b587520e1c3da47bf859e0bca3dec5bf0bb51eee0e690dc8f7302e426c47b586163efa3d7c38d055d1eb616681db0b311eae2af84e71ff11e961df83fc8f4712b4208479d86020db23cac47301051e4e2bd85108f0b1284208477d894213623b9c3b907f11dae01383fa8ed33ed411847658cfe1aa23b1c71d17dd1d861dc84188ebf14642f484188ebb15ec354475b804608b23aac4a108311d4e267865a8ea30ee41fe474d8342068c35443bf877e0ef433e474583821c7239cc0e309b10bb603682ec8e6f01c45e9473580963f02397c69d1f990e5603683948e5b001c7c9416780de059a042c06d010909d60388274810301b4040445d80e611720b5c06f02d508ee02a823a8257014c095445b80e6116a041c06d0105021e036808684f301c413c40a58cfe0292395c7cf0f551c9e3e787848e4b1f3c3ad47238f9e1e8a38fc7d70ec91c763e991288e371f4c3af47198eaa1d32388c7550e891c3e3aa87368e1b1d5439546fd8eaa1c6a37cc7550e191bde3ce877c8deb1e743b546eb8f3a1d72370c79d0e311b7e3df87b48db31efc3d646d58f7e1da235ec7bf0f49192e3ec864a8d771f643d746b98ea61ef235bc7530ee51ac63ca87ba8d5f1ee43c946ad8f721c7a009c7d5002519a63e486688d2b1f1c334464b8f8219a2009c6d5002518c634d86b88c5b01e47e844dd80f21372192c04b0649027e03a809e813701d404d45e38d02178a199c6850665) (ReplayFast.packedGroup 6 0x446e27f8fdea233085c18c51178b92171438a511582be3e02889c5f9222312bc208510d8d0230fa832c4e520c930b6185838706f20dec26e817102e630b2885c30b073e0dea884c26d220f0c2c1cf837899af1a74014831119ad44161dd846288cb4054232510397f22b3a876c69d21d944061658654a1ff170c5b250fd96561b4452f50fb804a006c08d50f78b9a19f287ac58d0b0e2c62879c05d02b943c626e8378a1df3efc1bd82d3050543b61858c22a1d71b4446850e997f60c82872c04f00961452870c30b0701437e2718c1e9803300460e4c1f87aa307c600cc010f4d436e5a586d114e902362bf808ca1af1b243658a6287630ec459650d5821213da869c4e30a9a0f5427a4c3f8d3a30fa867c04f07f9432e2558624a18f1b2c3648908a18709b449c50b7821642345c65089a1121e9a859c7410d7a2f2a858c6050bd929c653886d1168d271e2f385e307e6271a857d0e90cb542b681e8c398ad23f7a320cc390c82224a61cc6c5187142a60708f9905e53f467e8831ea14b40642eb4bd797ae2f8a851c77f0df20572850c4cf0ca5427e30e86529833306460e509d86aa1e1a84dc047013d426606e82f298731b4446943c7878e30e284ac0e505e5424e0238098a1231784119508fa1063ee636486cb11253ece7d986cb1f7142363d387a90e221bdc18f866709f1422637b84fa9f9b0c2c7e65039a0723b7e3648edea1072344368889ca0fb28c43688ad69f67239436188d0893f127c7d9507b84362b3a83bc39f0c4541d61eb8fcea0df1a741858b78a0d708cc1575003a0060a224cec69d133941a634d867ca0cb16342b95063a09a127c247505d83c6225282dc7b30e463072829ce8f1efd412682486cf0d961b445ae5049a0921b243638a68a0932a1c3668a6aa07b40f4822c6c90d96410e35f8a6ca07b40f436286d116c140f654586c314d540ee29b8fdea0732a0c3688b58a06340c4819c6c90d962562818c9950da22582817c2c9051140b606f8064a057009400d8120a04f006c1194a818d962a02812c4ed0051408e1b38c42a043199c18c501d873e189a80cc6f70f4d405e826901587920eec2f050038422080c2f14ff187ce306a7f4c1d101ee05da7f2c7cd0e7a1ddc18d8fd18cce13da61dcc3b20993f3633f869d0cf93e9e7d3867c92cb259429d89829f9313bc33e4fc189c624547f284f49f731afc44f476381a21d8a3cbc5bb1fc61e5a7d9c4ab0cad3eb67d686c50da22d327d6ca770d86298a7d5c9b90d8626b249fc93f1fd242d27d1c9bf05613a7674e86c50da22bf274eca3915131b0c52146c18d821b3c3688e9c8d832a2436186c114d12a2654486cd14d93e7e5298f9d8d86291a7cbce87132e1b144ac4f939f261b3c36889929f2725647c8c6cd12bd2d5e8638f9114cd26464c886d10d9e2d5a4c8ca670d9a2a024aec95d0da226427c8c6c315093e361f98f8b845217927c2c21b1c5d3e0e36289ac9eff2bec3658a389dbf1b2c5334ec595fa1b1451c4e9d96be1b145344e97993213ea747c6d10d922902743c6d11d0d25962a6853912c93a1e361896285a3082416882888a9f15342a78539153539f634086a880070ae40014ba180ae2e82415c1bf1055318e06d806882cf318c0b34399857e0e626dbc6791b6d1b8e01a86e298a309446284c238d06308a3cac0c50f292e7e1668b9e9cf3073c2d34737857e1cda22dc49308b532d60198cb4991715fc6454bc7839604ca066c0f7178d032606480cc9cb7073c7f84395817e0e52704c06f00e641d2703c69d02f6009480d80b7209a074c0074c0d871230326fec1d50c4137c614182d5059219626f5c4b105aa02ea6e8c4ad0a4e23da14bc21d052d373e185834a97c704245f14bed84362fb26e4c55f0a1d2f2e2ff8bca9b8b008c00b82329b77008c651c38119460de26dbc37b07020e143164d6d8cf60d3a6a5c30507060dea695c0d9013930de0ff8c369a4b012c0914d139e8e3d4c30a8f30997b0f5c5c64bb1997a2ec47474cef82a63402676c0dd05f533a67df829b0e5d3396299834e99bb18443078ab699b72c0c1eb8adc99af19f41df8cd58b9a00a2669c3b90f09116e1db846d08b5137610484dc999f012404b4ccd9a2a050c6ff4ccb8a7e15142a58afa999301a403380ad00361042662c57b0a29330627184f4996f32dc8684cbd830e06046e24cbb8cf60d4a65ac187196932de03881ff002532d60608082996315f44f44caf8bc232b633b8514995315ec27385148dc70a4c04244c58dc61312651c38702ed32663bf87110641325e81b800e992b08741908c9397f21772008c01108a532466c3847119f9323e2e285e298df31bc6b04c678d0a319a646c73d064112162bd89e8854b12141524c8b812a123a644c21b2169321e6438d0519d6060c6814c87990e33bc0c28d2a990f061c0c08cec990716fc2ea4c81821213ea63fc243048e35b263ecd1b028e34e263dc13f1a0131e609a8d2298ef31dc0aa813d029237e263bcc771c2e050c6f84c77826e053c72f4c7584761c140954c739a4a04d46894c718a121aa2637c2431ae12c9e1c68b2698d704f40a48dfc98d3093c6a34c6787163e12632cd35049e34da631c25504ce3ac262ec109217a1d0c37b8be298b738fc68582551c6131665ea90bc98a73b7c12a8d4a98a309341238eea989b))) (q (q (ReplayFast.packedGroup 6 0x2b968d88ae4a36f0c3c0144f5789461362785cf570cb535be6b78f0b04ce357a6b7c24f04aa35ba8dac2d9048146ce2ab855b15293d5e26c84a50ca93a9e7998f5706d23a9a8cdc1171e992c362c48b0ca2db0c0c19a4ef19e2e3bc41238d72a29345248b68afa9e9b305c19a830700512cb656c845516590d868cd83609e833d343598f40a36309641218d56a26b11147ef4a35946a44d28d7cd751e6a093478d4d6989de0c3c33e4c518afa3df4014810f0a2126f633d834a8aa7154c4de4ae59e0e31446b446af86b61aba55fcabf096e2b928d6c9d30b1a2752131c26304d209941298d5481e703cc07a867ca3570c3c1a55163a2c63c1c12a8d68a34b15fc24651a183ea05e28cdc35706ba29aa1b0c99506c225628b1c24f04ce355a8a6c08b055944d689a8a40946b155c2a58a34a26b14fc5284c9399260c62540c6c7150144c61dc8414a24f170430b51159a923b741268eeaa2130e7c31850f187ae43c280cd01919810a668cd829882e30e1c1d1817106f543c61ea8a909f830e847c0c63b0f1d3dfe1d0912706f13a3e2be851099ab152c5884c3198623e0265ecfc1063115de30b8c310aed057e185815e97cb19f45d3c5cb19a905a61f2816894df0f7c28a415f82be29bc27386830c5a0e1c5d38171207a41248d2910694df18b48b1903c8d5f0d7c4b046918abe27a20afc62d02be40f21cdc3d7211232f20afc15f0736435c0af839b0c5a436a0afc15f0d5e3a3c3488a6f02be44c43168387209240c410e830b221643c48839077226a05c48a685290212155c627886317c93a3e36589088d2329bc0af86af0d211cbe38184c08d230c14342862d070e40e436585c1187e29548bc91a109c60f5c34891850baa040c3cf83351fc644543974a6f8d5e18b47bf415f8d5e18b45959145073e18b45ac85c1109e0e1c824878f0c46187431d85831fb6057c2ba878d0dbe442430c46af8d920e7c74786d12356138c316839b070e20a454190490f1e188c318863b0c3a160c7ed815f0aea1abc3c6866f0dbe0de41368a6ea35718b487e51a98c66309432a91a78f5a194a38dc71b0dd146968a690f08d5f170452f8c3f0f1e28c430e86aea33f1b44487505ba0b643ba8b1d16320913a3e3168e8ea2c70e1c1cf910b20ee1e3c0b886390b4129868b1873a8c5b19fc1cd8a610c5a3eb2530c67f070e1a7442f8a609f832fe45c64a61a31629841c3919f16ae3a742a78273061640ec7e05019a0322e32530c67f070e1a7442f8a609287250c23a51a389461682373c6e70f3d29868c586d10d860e1c8cf830b14c1467e33f862ca3171a741c3919e8d5f11548c5459588ce1abc2ca506588aa419289ac387004644d2892d1250c45468652a8fc114551bae37587a6a33f15fc3b2519d86ca1e1a530ca3314c22a1452185511f8143be2e08618974f1a745d390eea3371c3c3d45199843a283a600c3d509c61834600519781b606c2537c6190b82170c53751958e7a1c228c9c78f0962188a8c8c019004604828c7c4ad0b41463625583c72099462e48a91899862185a8c3c02709e1461627c901918391de63bc9152a30717f4567517d88aa11d2861c21922f93f0622a83d719823f043bd815f0dbe430c7df51818a9a307a8bfc833083145f61eb8cc1203217728a7c3d718010e6e1cd914ea2e3040c29b84f69ffb3ff429a510d879617822a7ca2b0d8a2b621cdd1710d8244342a7839aa2f70fb41165179a0fa45de3658a2aa2eb042474b51738bc2013c11651718d0218b2891c69d224545be05685a6a2db156454b516b816e13628b4c61d0b061892276c4ed1f11459e2769068a2cb13b433e51639fc615d28a3c11304560cd23bcc78b0ef2330288fc583071e188a616cc110bc1153e2e2911f070e3f342a78c2d02e64592616c5c51f9a447c7ef85230ad10ef619f837887371a741c387650afe447c8b183bd014a30b41cd8643015a1334179865a877b0ef47e685c70ddd2f5e0848bd68c5b0e1c185839f21e2441c83b878f185a18b429790688a9f451c185872f21de179400c80270a9e02941fc5165983645941ee84f0a2cb102c1de51638616194c32a80e505e60e6c1648378a2c343f48afc6c90d9629525f3c10917cd457631c84cd0ca5456e2e285e4a2b30f3c50c515789c611542a683cf096e13d48aac4750daa1dea8a9c4e30ae945460d581af01aa026a8a7c3870d0240f488590f1220e05c4824914d873e0c2c34e90770f1e18e431685a10a5e19f28a5c6810b8a19f28a4c5510aaa2aba8a3c6790b9243ba8a2cb2b09c62bea89dc077227544867b68ed70b663dca2a7c02309e2448229dc53b0a9e156c6658aea8a77451c8a2853aa28f2ba457d85471529451629e8553153114ee557853b1631432e62b84a98952432a8a1c4e9228313ac7c4513f8ab6152c4c1513d870e19ac1bd81cd035544ee1bd837d00f244b2491c545124544e603b807906f944de05380af03ea1f6289ac17321dd44c61c3910b02e644c2899c54b0aba2a62898c387221643c40b88132a25f02b42d0512d86220c4c014512b80ee01d40d75129817202b417b466b835619ac0d75063a0c6123226dc48d01b2136a893c2d50f1d43c6185839f21e20d4a892c5a109621e3a891c3790c5a19f2890c6810d3a0c442e4867ca23f15f41c386810d3a1aa288ec2ff0631) (ReplayFast.packedGroup 6 0x24147244d6380f201dc1cf90e098d331a46a14d539aa618546b14d458a160ff267ecff707fd000e0c18002941301e403b83831411032605780751a8a33dc06480d1210e33f26a2c0c3018a03046b590871a6d33d667a8d4505263592944c4cf0d4e0f9c24785e70d2e1d4a943c5c50b8e4a160528418995b15ec1f78cad13914a0e34d90f69f170fd47c55281855e035c04c527f8d92291a93ec201244949ee4c6821911d924b610d8217125949e63688a50a4ef199418c415382a2053409d81530cfe1a141b38bf71852493c5c5527586ce3292939ca9502162282938c4810a8549be33f9048a4db166c3ea48b791a2042c57d47518d021a0c3a84877916e042443b526b8da22d4a934cfdd0ca5499e26a865a8aef11542bb52658a6a157c3774371860209bc1b844a98ca61eb432a446589521192931c08b056149860ed85a0a4bf1a0c1c6885ea4bb0e9c099525b81e600a2907c61d18091dae00c876aa40b15ec1f7850e9f933f240144fdd8962483a786c59d0c4537960ea8de498df3c346378d509e1b3c3412682471ddd3c3677282591e193bae8b6836683d716cc0f547ad8c4a1eb43c74e8d8d4e0ab2744c57d246d39ce01e92049c3747341dd800e8dcf138c2e083d70baa11543734e0d809a143a6eecfcf09c23f725f4c4e517d12dae6ee8b6b030a3a22705c57d0a2937262738dc89bbb061c5b54905852211c448242d585aa0a2212bc4a1082d092e12b8ddd04963cd41218f1a9bbb377412d82491e0d3776775824f1db9095e12b826504be094c76d42578496091412b8f0c95cb098c572424b9dde3b941258ef29b9b15ec28b4dc387a21752406c80d030a06046e6480d9b86061c74647ff901a042c3ff4dc1803601926b9cdaf1c1a060c7104b739c16060c70d4b6b9b9606046e04b6396c62daa4ccc217043226625b1c6030c16183c5b14b6b96e62dac3008b6496e717fc3048b728ff718345b547e98fd21fec1488bc29a4f09346ee41599ce605640a0813f1ae505667398d2302b2349a739c15702aa04f473952598416090292bc0f30235396609e8e00837306e472c52558872334a6fbc05d1a3131ee00b92548297052c63d4d219bee34846854def9bde04f46814c7b83be31dc63d8c78a4ab00941fd5253826a04fc6d2488581be2212848c0412121494646581e9112d493e06d845ea49b02ac030524b81ba0b2c17d466b8cd6072c0d551d981ee47627e1c03f1f85492601f8120a48f129c1e08418a48b0984684524383d2078c447489fa48629b40f1889ea48707a40f088d2a483124c261523f847a08b248bc3830669241648286d1122d48f6291844c9673045c59c50a3a14613ea91dc91f0aa224ca91cc55b0aae247291bcf7d0a1d164e2c98466a46b1a9c28852338896037c7ab4df7829204f46fb417597aa05d2918c21b197948be7eb8188a45b0fa42f0522b826e04d46a052298cf20d3a325c3010c95489e1f48c1aa44b17dc8da4399837e0e628d2c095234905a62bd8168a28f0e2c8a352238d3639f2371c0c30dc548867e2800e972b009c5ca4dbb862236ea90fc0411fd548762e58410a437078438b5219807e019290bc7a10bb946a68d48630a42b042c85e521387121aa21fcc04d07f148467fa8f7f9fae42f21bec78f05aa3dfc1be80fd02ed266e31c899a8e2f138c08384f70e2e3fd2907c2cf173542be85786529c8333347208d73026e39ca906c07500f61232905c12f238a14d2904c12f069d3f268db8fc8a40f01dc03a80a7015e468289dc3690ae2203a3dac38700ee01e405780b10f6a44ea902c0d30135480e2e383e30bc148060618002a3a347442f351ff814e3c2a690c149026a34828fec55b0aba20ba8fdc679069947e60ed83a8a3ef075405d519b87ea466a8fac4eb200147ce0338396a3e318dc14451ef871a15fc73e4865815621928f6c1c9200147ae0268120a1eb0c3c8004b0da1ea2c3459551e98b92178a8f3c2af05620bbc14446af86c61aba88ac22b22290a5613782949247248c4994c7998ee34e463c8d0ca3cb09bc8df8c2f985e1862369c6d3062d127e62b8ce3093d478e1b38eea8fa31c443e88692a3c30f8c807c4e90a293cb60e6900f03e93b9e03b80791f7d1fce02e87f29bcb076c1bd4de18c8602d42d34dd59baa3cb46f282911dd937566ea828d052637826eacdd5051e3b9a8efc4a30b4d477605380b105e50db6137836ca2d702a48b551dba3623c2a8ecc1d102654026027900907f11e5601b8794a2e719e41029172999b33340a781391a4d475e0e9900091fb008c47e51d5809e17823fbc1ad036201dc3fb80f12116013400783bb005137fe23185c70776179268ad1d51c42345409e8dfea3ab475469381491cc9475609a81371a7d474e34086a90ce2178a8e8c3f90b8e178a8dcc0d72371473e16982888fef009c01190010fee02dc8e6d04d001d472e1a7834b03ae04ca276c68123861a047e484eca2df02a48b75115871644528e4c2d70481471e16d8642a38b12b420951c3860619f224fc49f18ad44567c48309222947068db867ca22b04341984ae595ca4452899c55b226546fe10b90b4a37b0d3c7a4c0fb0cf93d067a08f48a377178c33c85c70b920cd4086802886130c1c1848028a3370e2c1f1919aa36f0c348db51b9a362195a19ec33d0cf946c605580ad0c85)) (q (ReplayFast.packedGroup 6 0x316a5d8c04f07fd0e56632814f17ae0a6c5da86810d0a071c5d887c705e20bbc145864518da0e542398bef8cfe1a145f74395819619fc3418685072a1bcc1b386af10c631a2636c0cb0d0219fc3418685009e0ffc23583950de60d9c35791eb18d322c435b813709862fdc248827098cb2f5c5d887c70cfe1a0c34283670d5e218c4588c9d026e28945fb4c5b8cfe1a141b386af176d2fbe1b386af19352f5e33f868506ce1abc621414f85462ec45eb819b029d2f5e15187c70d061a145e9814f97a2053c62a4bd3808a048a5dec46d178a185422ec76f161611725d8cbbd17612f162369240977b1f1c33f8685177a05548114bbd8d061a140a4886311612ec633f868506ce1abc6144a938d662a4a5cec6810d4a1a1417889bf18da2e4603a81c7055d2ac6342867f0d5e0d9c1308ca4944b072c84348b18cfe1a141b386af17b51f1e3e386850d02371433f83670d5e32941308c428f8f005c178875180c22f0a0a7c67f0d0a053c130902285db0bb45e988b108361a8c340868319860fdc512890485db1d445588bd308360bb41518a25188e09845c842ed95622f0c1778751000618a45e9841b173a334c2d88bbd197e1f1c1764b9d8ea210bc20d813117611f1e3a8842f05de000c250841b05e21f1c5d842ed8ea210bc177865117a6106c33f868305e20a2c176856f19c10bb601680bf00a2000c31481b309362e74176846b0ef92e76337867f0d0a0b1c6558cb319a614ac5e6475195622f4c458841b0d021a9434182ef0516331c66c8b9d07ee1d44512865100a211ac23d8019002a00ac0278bc519ce334431482af017e126c14481b305da0e741638cb897a719fc342836717a6109c33f86850d5e32925e9cab1178719fc34283670d5e2e2a5dac02700362f4a5d8c67f0d0a2ec41b386af17ed2ec633f86830d0a050c1b3856f193d2ac620d82f100d122c620d88b1083e10844018b9c9163106c45887f9144a331c2168b90944b01243a848b18966106c35186810d060bc445883f7120b3f1424548b18836331c2168069172121e643c8ef31e36091c6ba487990f209541248d4890f33b741308d5684bb097477282691a85097612e825f1ac10dfe1bf81d306f121c6458810910e12126424887919ee093c679487984aa099c6ec48499bce349c67f426384c6458c8d7416782ce31946a048418212041c43c483d910a1d2a241c0d909063d5a41ac82710573aa412a8d32904f09841248d348c5b316c3168d19049a38d2316c62d049e34223a5cc6f0e9638b4634481384820d4a3a5cc6f04b609841248d548297058c3a5413998ee31e40a58d050272346a407c80f144a1b44558480f8d8a1b0c50c480b81ba4032401c0dd00d11fce2e18bee83cb07947fa47f1887217823f4c117071615f489547e7909220f23f1c4e3020e13da3f0c26f00f601d403c807700fe377c6df845502c6204a060c4cf01811f765d88d728007000c3edc6cb104d1ebe2bd83ef24190ea61f48dc886d7203c405845510250c6e1808bdc85f301d403c87ae838f005400f82328007000c5dc40c988aa46242b940c180f601d41f38488800702cc010801d002a007c00192850e29000e17c80a70006005405780b3004210440fa807500ee05e400e8fdf0ac2467409040038166008417c8411100a46743c38015003a04743f2836b05f2029c03280af03e602cc0108411016201d400182fb05e63f7c67a852b0a4e30941d480c1038e032409e8d96838f01ec03b8e191c46380c89d8e1c819302c405783a9014e07cc03b8def1bf61f8a060c07b00ea01dc6888d031a0a33ac6808d171a1e1264060818300a603b44154003802a007408e87e506d60be4053806503f202bc0f980b30042104403a801f00ee0c6c1198fdf0a56148c293914b06720cec0e3862d1a06341468580c91a1e000c675462d84aa099c718431b802a029c032807500f20aac18d87f31c5235aa1b5c0af014e07cc03c8bc31c261f840f487e6863701e403a82ab00ee340c6828cf10fb633aa17cd19d1fee0be4205909d0c5a02bc05381f5002a0074090807500ee05e43f2831b176a0c0440387dd03ca2f0c1b58e028fc7060c3ef462d9002207c40e8c5d10110c6e05780a703ea01d403b8015003a04840bc87e50c5a1f8c18d87430da21bdc41c8be310811f8e36888068c5b200440f8bd710390be617c8cf50fe10be6504840b016602bc053807b00ea007400a801f00ee0a2c17c85f11fbe10fc2b288f703ea048424481790fca178411a87e9120a20d440d87e31006087476d42f98516282405880af014e18b40f9928f05f20a2c20580b3015e007400a801f1fbe3fdc22188f7024604cc3f28c1b046a33c46b58df51c530a441478e28a51f3f7c946c43f0ca537be02b8def026e052472b4def9bde380a6fdcdf506d237ea6fac0791c2604f46fa4dfb9c3204f46fd528b80ea01e41564e0583c2041470a4bf597ea38126e3cdc71d0a06147074edb83c204147074e39816602bc2b085a09c5b095413382611db5069e8df81a70529351e1c687d899eb01e403b830b06fd33c603a807919ea351c678828d19ed351e14782911a8d38ae1c282ac8fd301d403b817900f638ac72385d30fd236aa482c075170e24126b5c07500f236846ce828d1b4535966ce85d31b51241603d8075091201e47168e391b5a) (q (ReplayFast.packedGroup 6 0x4ae0958ceb0b32367c13c86db997e368a13cc02300b201c416582788b3333cc095c12b0e0e1adc20d8c75088210f42218d9b1b5a36a46d785b71a06343c6d1807118da327224ec1ff0a4e2e12095c49d1b4e07fc6cb801d025633ac09e8d9b1b662e7c67f449d83fe365c0748c350a3204ac6758b85027a10fc6cd8dad1b6631a40388cfe825731d4678407183fe365c02981b301d2009424e82cb059a0b246cf8da71b42070c038812b20ae032c6d68599087e11045c28cea8b33104420985190bd230d43828c36893b07fc6cb801d00b202ec65580e119d60b1609e8d9a84f31fbc6748db4825741c436d812b0ebe30da0ffc1ff04f2368c1658d9f18b633ca13cc1ff017203ec07c8025174a2e8c6328d9f197204bc20c41ff83fe369c1628d9f18ca368c62d8ceb04a20d046d241ff83fe12bc0ff80fb01f22e945d1887f03fe03dc6cc80f904f243e41c780231942190c6d086ab0731119e2998cf684f307fc13c80f71b3206fc1628d9f00aa01bc07d80f90366007402c8ba51746119c24880bb140236c424e84931b5614cc43f9246893b07fc07b8d99037e01bc0d982c51b3e015413c8467003a016424880bb140236c46d685990939280624a8dad01ca12766638da284f3007402c80bd019602ec2528dac83ff007402c81ff017a032c05d84a11b5907fe6da81ff01ee366403781b3037e0b146cf805504f243148148cb3071e0b146cf80f901ee008c6508c371b4109e607c80f7093a126c6d88dab1f96491a0ffcdb501ee36640df838f058a367c02a80fb01f206cc012801700462e945d1867d0b8a32846d0838103fe0da466c873704f20a2c30a8dab046236747d882191b62189c3598a0099b301bc0d9907919b24342650c289188a0a0a162c0f901f62e945d1867d004617d412041b3858a345c6da82c71b4e0d2419f8d971b4a32840a181b29a2f0b14159802319d317dc12045f38be619f21b9cc4509ba0e02162c2b3004a005c00e80591b3e0b0c15b82bd1b4e368c6d082c5195633ac68b912d06ee0dcc67482471b39345e6cf82b3057a36840118288858b367c16284af1b69344602c813288bb125c2598dab0ea2340c30a83b708b91fbe24b849b1b5a1fbc6d54d0f883616dc0658db30c9e13242358fc69a17093c6cf4d03819612cc6d5875109261302636c4af00b20b3c6368caa9a030b3c8534c4b81be01a202cc0591b3e312c679ccf319d5032e06580cf036533ce12a8db28d7302a4034425f97520a220d9cd9b18ea33aa02cc1b31b2e02a402c8ceb00c201046ce834304be36920d9c6b919d6016602c8db524fa06ca64dc1d50c451ae605481271b6633cc6d1825b0dba36720d9cd9d04c236ca02ccdb30366366c0e58d97028601620d9c15500b3369412a8d9f00b20d0c6cb4059827a366c0a18da5024e2e140298059039a369c16381cf1b6212740e48d9900de06cc37f86b91b6607346d382c7039e36c4359849d015202d464d862f0c8a192417d8da2993702dc05a8ba5174617a4120833b24b208345db8c9a99ff099c6d14cf7895e1062679cd9718ea03740348cf18886366c0a08dae88c30374165846099cf0e247f6427181c209c212fc25f1b6531d66258db301b6419c7d080691b3a0064220825b244a31d46d14ce1888237047c74c4b9b3e36cc6328c4b1b4531d6329924a801720cc20940098012002c63a423b84761c1461e47638c9a1d8a66dcdb519b3126c7e28daa99a303e47a44cc79b5a037c661cceb197f099c6d94cb98bea19f2659c5eb1b6532ae06e80ba99430cfc1a492531b2d31a62498495092e36ac6d88db500f6491c7ee8c691b452dee1df8b7a993f07640994c9d892e36d2399c25b1b4518ae06e8da304b636ca230c46104810346068864f098d09d616082750e6618aa64dc67b174a2e8c2f4917e98fb10f48064c6d800636ca634c5f71b3e31961278db298b736cc625c24902da3672623c0bb13361f542518656988745242ae91b2829f053c2fb82d9095e0e9c3214bff89ce49925f7d0d721b52f6e8cf893296d72dac5ff4bb78a4619f25d6c52d04152e765ce8d3f1d7e050c7324b9d98fa05140ad8e5e958b312c623847317592ac6052836686ff0e141bf48e9a47248ea430d1b70699216e47488610212216a474c105020e23a24b8c4e501911f1e5c38e488ea31d4472684711b591d46239846d1b5511f65ac85511609053e16c85f7095e31dc7868642807b053c5e1867f0d0a0d9c3a8803d0d461a04341868505da30a45ed816d18861f1c64f847d110a028462d8bef194a327424785d308e62b1408489708f8f1d44176815317b51d463e38c68807b053c5e18ab118da0e545db8c65029e19bc35282f105de0d343a88019007a090415786530c6a47c41ce8b9c98db010463c4bb798da053c3e382f1178641645db4c6598da22146324c6d8f8e31943418685249231b263bc4af18ed31e63408685040208ca63bd2250bee009c20c4ab1829e2f0c55887c705e241645db8c6c98df336c5b24c6d8cfe1a141b386af1162054c64f4bb783be1a8c352867f0d0a439c1ca86af110a028439888b117de32845db8c9d0362123c0c384730b66229a634c6830d0a4922632c14f17852ac633f868506ce2ac25dac01b08252ac6337834e872b1a1433f836685db19fc34286ae829f2ac4176814f072a) (ReplayFast.packedGroup 6 0x19a23c4c30119251d9e1f385e68e4f14d40978b8e8e4b35fc2378d7c8bdf215473d45d5906610422ddc019004604722c7c0ab1f31162e02687a48af30cac431451f90e2041c08289768a37413424444bb81b62df2248c49916fd11e60258047035d11de07a902488eb0f442fe8c1908f110d64e182270bc910ce078817687a7011404c41298af641143cd812907a610cc22a8b430ac22c3a219c57b208a04a41e9851b0a0e14242198b2110b22d842af8ac1096e10d47dd8c570e7239347ad810507a226845b6849103fe01746c344359f8a2d840f18ac11d9601744428d3a886704a42b08b1b0da2294a1e9cae70ac22b32094d0450a3614242bd85190b3e04a45698ae715b2161456c81e30d4e0f344b9810503e2388a094c129207a159440741298f36146c34f85370d0611d409483b0879b0d947f641298836146422a84e508ee16142c7858b16aa04a42bc816313f60c2c160c833082904a634685c310a621443c5878d0e4a1c9c39586df0a3e185c30d8129058201743028433086a17bc1e683d3097632da23bc4e517d21e2c3c487270f323fbc5aa84b703c616ea23ac79b0a36141c2bd8537183617545968b4d07a21d9c23a8477096612e403e8b5f0ca607c431a8c57113e23623b3c5c10ece1c8c3068dc28bab12dc0f18797166217041e8805d0c1a10dc37585d48f2f11542c287971ef51e6e822851b0a0e15ec29b8b5b15c22cfc5ba85650ac22aec2cf8b1f096e078c2c284e50b761e6c3938fef16e2306c5b481f107a23b1a43ac21b0c1643a228dc8e31f6615ec45688c708aa234c28385370aca158445288bf096e13942c28f7b0a361e2c1e8872711ae306c7f788dc89231a9c2488a0d0669217e3428309239a19f212ec87904a60972122c87904ba09441228d508bb3086c2ec8320905720ac42f8d37048e3ac242fc259048634d2415ceab1a66093475448278046005c11842998532175a3f7c59f0f93076c31843c98792118a3afc75f0f9220ac3f785b318a51fbe77182551a9d1f2641382610492357c2d98d5a8ebf1d7c7578f010b663bf23afc75f0f92091c75a85b31e511f266a085b31b251d7e6268f2480c7044c031473387ae48c2383c3d70ba90fc61f88cc483570e340d545d997f21762382cf431e620da474d46ff8436283a36dc3891409028e15582b10d4e0e14051848a8d63123c24583bb2099018e11280628c5f041c084886e8c5718ac083810910e918ae45a810512f50a36665862b0aae156c57441b38366379c6eb828d1bc518ae6658b19199615445754599839242022c8c30b21e9051e72081470b2237e40a88d228b23051409d8d0c8b1319ec1a64525816a090228dc45512862fa20acc15917390dc6180821d06e209bc14b8185063d131e2739204894f042c24ecc5909f512461f183f50a1a3d3222ec68524250f0e1f28dcc867b0e2c4bc42d9a00e05b432d42c5844a046419a409781b2025a13cc3870d3a1a0c42f42758cf20d2a0a3cccd028e056c677426588fe44120d9c1b31e5e0a4477741b385260a3c7744165819e1f22095cfc50911018e18289168013018c67580090db501c61008b7a801300240318ceb00e2365c07082c480e300240318ceb04f201c40708d9b02ae14ac6d7407180c601c2065c3b9005100260318ceb1b66099c6d180091b65016630a82748013000c0318ceb001201645d28ba30256095413082690196367c6ce8da52082080419f833b16f636a42138da91b4e36d425684a7094210246d8862709121d44549412b8006016416785908197018c675825504c2367c5d58d9c80c736cc0318db518da368c09581651b66018c6da8c6d1b46032c05590111a1505966d980631b6a31b46d185f71a15032e0318db518da368c2578db30006016405d82d91a15018e6d98003001205942f485eb1b3e2ebc6d081b31b5a032c24b864704ca36740208201202200a405583b507720f040318da91b56106c5de42658c5636cc0b285e9036636b42f58d9f175e36840018c751b360164031841b087a110c6d48daf0b6e117425390410e65018e0328063176906ce06f8ce082cb36cc13280ad0942129c6d68dab02ca368c0d984090b2e40346d48489170e456c6b2841f151d06ce1328db3094236b43238c751b3612b46d885b316a20994250909e82cb099416f80ad017236cc127825b1b3e36740d9840902c909966d9800300122e945d1833d1b46093c12d82651b3e36746d28041040200a41dc83c3078a4244191867c867b36cc001805901ba410462d8d9e84f3002468841ff8082019a0d9cda304820804095c25b1b3903a60998525067901ce07e80ff197101c66618da2801307fc6cb8053036603a40128009092212b425384a1095e36c46d58dad1b6a071403980cb0dfe41b435b85190a3636bc0388415083610ec6d48db30c8e2f12038c009095a36c40ff8d97092207142508dad019603a40d984a71b5601cc83680530dfe1adc86286b1095e36d405680170bd210240328ceb1b6610b432384c70b1218ba004c017025600246d68071205a33aa038c6db001236b400e805900e203946808cda80130094095841103fe365c0048db10a4e36bc13c849d19d509e663a81411b35002606580250256104c2f4841109de14640ff8d97036603a45d28ba3038a1254836806f001236646cf80fd1971)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27cc44189d7021607c408f81e1014a25144e0488d911a22bc084835916da155405288a0911b058c082835912f90dbe358818b071a0e14353836f135a29544498a6b02c6201451c80a5111a0d6c90a488d8216138c39d87431fc61b8437b8915129213e4227807d079612345b046fd9fbe14dc5b887868df316fc10d85b58bfe175a1b7c36f070a0e340c58a5f135622444bf86b086df062c37c85b514821a9c44683a914460a2c7cd838d0dfa0dba446c6f9031629d437c818b0b6a290435384fb14fa22345118691020617fc27d818b14fa16fc1458f9b174a1ac2446c18b0df20e342da836f05163e6c37ec6e50d611be62da8385071a201435889a703160dbc0528a130dcb078c1ad86e486df0dbc44e45b58d62062c1c68385051615442da887b06b604245b645b582163f9c3ba877f1fc61bf42da8f9b02163f9c3bf86f9014a268c0f1835b111916d60b18ff50b6a454a4dcc1e30aa21c5a4a2c6051c491ac61c683890d6221ae435895903c221ba435c1e303d221aa358cb8707120e341c28fdf100a14dc4a286d1128e21bc3588986928b21ac5ba894490131b444ad46b18e2e25d232fc6a70d6113ee1c4865f2062062c32f84fb10522e8a27dc18b0cbe0e144da84fb0316197c40486d113722caa4dac6d113f1202608284fa8ef31b3c57c465fa07620243bc84fb0cbe26d40828b85100a1e1c5b88a38970b42744fbd0bd0e861b840f18ff4936b197c27d88090ef226d44dcc9b906ae42f24dcc7430dc207847fa49b589f604143bc4809870a2024368896390221b3c4fb91a916bd20264d688090d9a26d48d486c31371238e36789f68ef30e241c28779128e1b444a24779814a0e243bc880192d21b444a7477989f60e243bc8959100a3f7c29b81e316e91de61c4838d09f6197c3bc80a50da2263464788050542238c0ff81f1170a07845a14779a076058c5de8959100220144a983d50ef2161c4b191a91f212ef6402860d0da225d42718c1f12b92ed63678992973b1b4454e4b8f8da22c8a32fc4fb07120e1432f89ab12ae29544bfc35b014a285c0f186e5820a42f48ca888c8cbf029427d8389070a427432f810503c21b444f38a9d217a01743a186e520760572446c55921e5197e368898689f70e3427d857591221b4446044fb83160e341c483850aea197c441886f11a202944508359111a23246478c1b100a3f7c10a83cb115e14dc31784fa911b0c0410d860d141e233232fc38507120e340c586d10aeb21ec435889d11260c04435835b17ba0dbe402888c83170e347dc86c90d96062c5ce8b8f12fe0e2452a81630c262954821855d0d1e0d8418090bd0fa21cec32f8fe30e8e15d488f836e8fa31f4485e45fb87722cc4209418b8d9217ec3658a1914aa1a9c1d48a3909c62e741c6889302c62e3c4bf868f20924a245158bb5217a1cec3a18fe30dc21bdc48a8bc103152ed6347838906c117ee86b85fb0d1e40f482487db235117ee4bf8b8f173a17ec3658a650b7e2e9610d85d68bf717ec5d286cb14c92e963478003174740f45d0d1a920912e761c286c9172b1b2c4d64b8f8d1e2e1e1c49030970b18bc4ba4b83820a222a3e1c5bd0f8525fe1c683890d1e40c40828fb8917301d4155460f8c1e1782420c841117204144bf4b7f8036418a4eec0250036048a4a6c6790cee222609781008313058c90a8fd70311183e4e182290bcd1626307889a85af162416b8d6c90c302c48db88608b2b2534444810b13b91266037857109321652430d05510c12df624d906c96eb255c38b895296e30d545b6cc591fcd25f685e81e1245d21de43b8107020a25f25b4c6c314652d868ac8a2a96bf3eac36286d113f52d0e7128d0504ce38524ecce252456399a4bdc67910b11bfe18086fe92970c04507488783d2078444142c393b2221c085894a857f0b0c15f8f0290e325ec53381e1119913ee27d8bd510e10c7e5ea831e967f19bc33a867b04bd2cc62cd8b82965b19e433a867b17520b4416a85f88a3b13942c6851c964344e47ed41298afa04a23fbc69d0fed2c7e0df920095c309345704a01887e2a3a336c66d140122060728880961f010422842c587120b12537c57b14dd280e2af8a028f6b00843da4aeb81b249c21d0c02117290df61d0837c95d30e2c8dd4ae7861e46f2104c2091b751fde35087f692cb106c4b24ae185be2e823dac0150f692b4e34291c29583171c88b4abb861a43da549c3b9201d2a3e2508738941b16c4669848a940b012c7f5447f809600a408d8863046a0f8c74443bb80920eec23f83fa940319e433882c0934304540878ba6920716fc2fd853d120525ee0f181e911311bae26f8677221a13d2218c6eb086125e61208bab23d125de2be8dc89207240c7e747618ec211324b9c38d0ec9250e1eb890320e9245e1f78c1a92072f3c3bd45ed8b7e17f42f648e3865a047a46ec10b09f5062608581888baf175c5fc88709103129444048d9869649741a748d78b9a0a22463c3e70bc122d6934865a915b15ec28748a5809a351243cc04d0a163cdc090487186020c7a42cc34d069e0b5c92c48539d6639ac09e8d5690a3240c368891289db0c0c276479b843a1e8439e92770bad0e1e2be81b102f20e1c8fa425d845e438c119424584ba09123ccc52923b11e5e33c830f061a30b23c5c10502122232334c5bf0d1a) (ReplayFast.packedGroup 6 0x25a43d2877b0d7a2aac10d85ff17e11e964b48a9d24e63f9a182c189155a30d47e0867f0d360e0c5048c5310fa46a464e926d01760c1442886d1154e2aa454e8bcb09c61e9c37b8c68860b134c5048305070626fc04786570562463411287a5091132760c48c5319270e7c892487d986a1b4443e8aa6991316043b24a8d9066173a43ec87d15192a96182839f1549314e1828383074637943114be397c60d6464c487d955630b454e486d8bfe453a2dacd2b013a035c32b418998b216d46448c79173a314c43686d1031225a2436c86d10fa2282644d19d1869314e50c89b91115200636888a08b6b30d433f8c53155a1a6c6338f8718f231345ce880110a208742da8669a35218cc8ee865486af0c045548357153116d618085b50aa20c7a2dacaa90b7e04242da435786ae1c443344c79934631d636889c098db42cc1ab431f89c6042418f90d498271a6c7c3803d16ea304c60cc20305a70a2416a82d30f1d06261ac81e103111fee3fd8bf0955b3064510ca210da22ab260cc6cd183131a659a91710799316e04a82ae98a7314c62d4c659796086417187fb8ff61ea262dca110da22a32629cc5318b3284c3688a9498a730d46268c53173b2e7450b4c53985a287c3688aaa989b286c3688aa6986f411c1564aa188aa2a8261acc3514461b2450c4c358da21b2c5574c2d88aa0f5c2718fdf0a6e33043bd87750dbe3f8c89391690ae5307e22a83d70dce45a45504c198d9e28625fac023230d2ade7b48f5d0ae23a8254bca9721e22ada48ac3d71425230648a88c08e6f47b40d846f187be22b21bbc3772035020601a829103fa0204378873697db08f42fc4be981de04ca5eaccd102651c963928cf882ab34a40aa8e66827f050c09f8d40979f045c19e867b1c152f1608b833d0cf614425e0c24d1cdd2ef641a8eaf174b35041238eb49093059c0c38848970f0e341544b858f421cf493b8bec96eb0e3404a82b08e1f045c1c58e0b0cf60cc212cc2591ab90dc63cf87a90e8e1c3c3888370829713940a54b658d7e04a255ccb7516ca183455c4b758c0a17fc55b4b6d9e0a09446b34b0f85a62cfa586cbaf1b9d2bb61f7857b195d2ad62be8516946b172410085e292930e9c786492d925a49ea42ec85d17e9191e323864f1e7d23967648ea10302392a42ecdc7030e06046de4855814e01923fdc70f05291c0e381860b19ba184c55a47038e061fec55e47038c123372339ced90b6e3dc2313c17902be40022d7c591090a323c1fd4591991e0ff2228c8dd02160c7a093c12703fd0d1e2c88ca3200106d63648b48824f06d421e8201008201840559011024e0cac5c24127868e049c42e41b5840201040da8b6c86f70e141bc41b588a2080421e8b85064e0c8c19f804118f206d434e913910aa0dea249cae30c122b6a168c2e305d625020dac041068e049c228833f040210f45c28061015a02a405380a106ca05b41688b8720ce014c20d8c79244a102c22185f5080a19cc8e68029238206d40bc8b7509d6189c14687dd0b5e2c344724085892611bc2608703010919ce204807712910b4636582d08b133df433e42d1970e1144100843d170a0c9c191833f20ce0104168816d00c2028405380a9015a2c3c0d88ba30b1210148e64589840231e425982d119721a3c33986770c422d842b58a3515da1f7491286590b112e8e7be8514961f10f47468c1b161d2e1e205804100c2037c05680a708a2080421e8b8506ca0cfc8338347088617d4202885f1efa0a3472881351da12d868b28fc88b5f3d547528f751e763d946f6806f058e16ba228c43d040201045c2830308a11d3e8e486b3a36a1e3a1ccc1bf07320da43a7904f02d50d1e35983470686010403080ab202210f4228840b16c11ace02080610156404421e82010d6646745c2c04117091ace02080610156404421e82010d662e1611985c521211ace42e833f008201840559011015a029c63c82010d66252620291cd10ab101403980288d67010403080ab202217dc0208061014e02ac808885d065602848338179067e02b40548201088617d4202840b10be3df42d08627051a39947418e811cee1acc44f45ef90aa17bc6dc84731cfd2176020806101564044053816d087a31e410085f5080a46dc1a6885d1292114660d845096eb1e3c2d4445184021144119838906612dc6539860b150d2db6926824096c303bc866813283730cfc3c741b78a16047a0dac1b5037a06dc0e18e8a836b06e40da81bf1cc106e60dc8e5695db1f74753887a953701e46f5474580de1d124bfcff30d251d76341875c92fb327c1a94763a38a3e922d7c4730ec516ae2d78ed50b5644824a4c03f24b516be2d791208ec7125c3b146499ede192479c4945a3ae05e248ac51922661514557460f8c1e1004608429985c6086414c470787ae422438348c1a2662a6c2ac8b189123122c6678486911b025483146e184360d5c2ff91028d6312ac00244fb8bfa16fc6e143af89d6046a1abc35719110dbe1c6908283170e340c5836f09f643ac0c584fb06de1ac41c48385111a27e41b081051656058c85e873b0e861d1c37090bb075e3fd2446c6d106dd13ee1b786d109f5079608283591efe079243ec87d06020d645ee44fb871a0e141c484fb100a0dbc358888d164a2304576810b03e2047c0f08945014a2a72446c805111a)) (q (ReplayFast.packedGroup 6 0xcc402581f69b6747241a74db18e5209aa6d7c9c3236e308a6d6c6870d12292a5c8ca2b07ae28e23f4c38d0fd1198e03c8075014e02c417d82ac89f3198c27c4b0f80f201d415749d380f22e4248ac3d1122926ee17c89bf24c602ea28bc5170d4e0cd22a3c2d5161e1e3a1bfc9bb0a8e274a13fc385062209fc7df837f086536ae0af89d69a87089c1f484348aaf155c2ad8a388fd315fc6a1466186321984349470f83c2226a184c70f0fd20f8c1844da9855e40bc1584da780d21fe461091969b4b045408789c2967f02ac1788b3f0551239e10d821911cd368e7e990689b43330c08e4c678d36319a685c69b08b9166e2ce859a95d3178c33c8ae8999b163c4804ae9a28e2ba2658c1e119612e062b68f4e965b27243d78d0b1959226e44d81e9119d10d61c48c17086a179433c82c4919323240f0905d14c52ae65988b8091171714666439d873a222a305c60b157117ee2fd91308a3b1a2c28e41eb8cde2cb2067c0cf03d5271e66d89c69b3b36745e7c7e9179d2f163f48bc497db17345f6437783a60dda3fbc69f0fed336e2e38cda961f0dd45874a6f89d229ba43ac19f0a12047a1c9c6a105620e4c157435d86ba21d26cfd287118d0df605a837c92f30b2c4bc4165837605920f5c1bb03d510d660684348613445418448c9912a07a44644cb183d221ba08bc117196136763f4919a9b37006c049804d20c536661df8d97809a0ffa2c4c69b0b110fe633e83bf0a0a0fe22c4cba70b112e8e1958ba28b97172c8b34cd78d0a282466b46499ca63b5c0a48d908c8f191c3244cd58ab6335219bc57d066d2f3e08b8bcf2286382a17ec2a305f92a7e3638a9e92bf1b1c4af4d738d36497a6b6c55f13dd35ae1f485e680b3126c02c4d65a3ce069433b86790202357e0ec81d70c45357621d85349ab7133c3b383e7118e1d4c34b85c70a3535561d18f0c866f045c34843098716205c19b81130611353e16686589a9718cc2fc46bd8a962782183c3070d79352620485a09a570f5c5194cbf9a5632fa69dc07f1a7535163648b4e99d733ac1544d43a44640f25e2c57d022e47845e291410a2134fe31a8658953b1a0c54e4d3b820e0022228c30108a134d60778c9e9a67171400192030bc2444c11e8c9099df1a042ef8cee9a4f33dc3e5862499ff2ebc67f4c53873e0e0c8838baf18a5348e2e283b92225180e3018c2a9a3718e43294603800641148d486029a2f0d0431146038d961b243018a649a231f747dc4d0f89de482a1d2c3a51f0132461f18c909a1b0fbc2f04d0b8b8e17244b34d038bc209d45764d01816a02a417b42758cf219c433b868110b203bc09980b503ae09d267fc24105960aa2648c5c507ea324267dc6d3001d33e660889c30bc118de12091b5220109d62e4824104e908fe31b823f0bf133ce67b865299e307849284cef89fe19f2675d093055932762738c9c99d30fd44e14cd38cf2334a66ec00319b933860ff90d90bcd337601489c319b70f842f04cd99f12171c2764cd3a2e6178a668cccb0cb533362e387629997134c26580ba998f170c0644cc39fa603ca65fcc0f1ce6113265bc6170c3a1e3a659cfd31ad132be25186529567000c1824613804e006c118460b8c16184c55941dd82620772650c3a7074a135264ec6830cfa1a7c28846d380221b4a63cc3eb18f21132649cae7005132463418f7d238131e601f851289ab133426a80ba98eb0e9405d4c698142316e0c582ae98b3309481e43a180360e82629c30306a631368ec8d4a92cf04644b34c31820a078470b4b838bf212b490e435785520d5c1564b718a560d3a573ce0d0a212aae2a5855b16352a9625085d4953f1b2c5b84a6181e205ea4afc6cb12bd287e2ad854b162d268e53090bc92cf044401441b58d8e06d24a7c0ef069d244e57391ca916b0ab47da8357808e08ca0c4cc3503120d5c1cf907711162014649488b861607640ea837306a520067f483528f4b41dc1cf8b35154a1e646a543cd98f62e8a1abcc3503122ab46268357233a201437c83cd1346253c50e87a5143e0c042ff835b141d1be661287ef231d0f3663a86d112262aa46328aaa86af06245568c35189a1a6c92f83cd0bae0d5c63c45d79fbe309471c91a886af200437c8357153e259c10d85bf0bfe175a1abc80506ad1be64a78a1d17061be21abc6d1153225a42728356879b1a6c22e8389079a142459a48019002222a071c0e311692ad60b184e515692ace3018ab2956b30c45ef45d7820a175a530c16314c12a9e3cf86bb21dd2a762738be4927309bc49c459b8b3602ea50dc30123311cde7da82328e4b1c94648846d08e633ea0d7c737035d285e8eb8f0d2001237628a88dd15692846185839f02e24492155c2fb05552376273856c90fb0e3462d485185520abc417c0d705f520668ec866a8f4b086c4a746bd8b760cd20c4c18918b1199606b809c8c3f01fc14c4305937e196a0c4caad03120c1450d8819143230d433f85510c3e253c3328a11187e46a44458a1d0216086c2ff8acf0f4e1ea437b87111fa119961eb87a5111623743bd86bd0436176c33284508c3f2ab41828a1b143230d42a8818910321e9444581072352287450b85ff1fce1dec35e8acf042a0d9430f47a58cfe30fc5088a17185a287a182cc35207630d433f8aad03120c1443e8c3f0da22a9c41791a91552) (ReplayFast.packedGroup 6 0x14ee0508d4887ff1a1434d83030cfa191c546916d0d0a1a6c181867d0c8e24c4353851107fe412400c8bc500ce182c29d43ff877e0ffc00c85ce8eab184c1188bb100821d5458a4931926215aa6a4c16d055917ce34285f297bf02a489741b98372273a498c3030d361a144988fb517be14543538fed1a920b146c88b791b3b21fc460c6250f1e23041d38d979f6e16826c8c69b0d0a3ed432383030cfa356e7e98d809a931a6c34289311f6a191c118801517421a6c3428613060621a25efc69b0d0a24c47da856d0c8e141c1f58d0b046124c62b6916d0d4e10ec28a45f38be646d2323c6850d360c0c33e914b0b921d3c342869b060619f45ef85c72296191c2ef822b12621d5416049318d0a0184056917e8c8f179c342869b060619f45ef8c1f0db6452c5b686471262010c8038061189b037432d493186061a6c8a583030db61a6c342874b19c645fa323c28d05ea09640508043200e01846ea80ab015a18fc32389310d92250260fc5130a22177c353916c983347243c74bdf86061a1434d914b0ada2f3e8248bc5a2ba45fa3f0c7db0fc12db65b68389178a442c1cf8bcf1bfa188a5e7c30316da2f141cf8ce7189a0d4c629869b0d0a36425e2cb6d06060e2460c833491831e3c69b88c096db0c0c02d8383073e442c8ec84dd06a52d6679e8f2704863bfa59ecccb09112c563f6841d03112a1e239846d1ba52356433821911a90b9e26a876085a30b4454382d105cd2c163aa8414954f414c81c918517dd14ee0c4853b0ace2db2541c5811a15296e5538bf0941728c4541845514bd21a67da886888f311e48a84a07962a2d9a4ffca5b17bd11f656f8b0516ce2cf423e90c285fb011c17e49db8c4a102c3c781db1a910c8e4e88a0713b627b44ff8c1f14150c266ce8309178a2f3c1918cee965729ac5ac821905c62caa59bc69b17520b4a581cad70aa22b1a46dcd9717620cd23fdcb371606236c4dc8b5285cf0b9c48746bd8ab61af2129c2530c12086417387fb1ab536462f9878e90db281c4f18a0b13fe27e44ed89d109c214e4436454b8ab6152a6adc6cd13f126d64da89b68a97152c45d4c1f8bfe307a6a2c6030d261f343d0821917962fc46a244cd899a1062639ccd5043224862ad854b124131be7578e69027a35425efc21918de31ca52dca5b17bd31be5e58c6e972f1f748414b6f81ca13625a4cb9723d20a02595c7fb13692c768ae8d5a962b17fc5b74ac9912a24ca35dccd50d922ad45f8879f0d762b242a5892113c22f7c5844ab58a962c5244acb1913f22cac5ac88d1156a2b5a446c57f1119224e31990488fc729544498a3914c642943f147179192295c44a89af0e2e28ea580c2690b7636422cdd0fd21be40e20eec0bb0b360e9c0ee464d9b8e1932470ca8311c2282c59e921b1609290644e810714812b6e2568760952f2b6c54b4a7394e61b3c3688b48914f12fc25c88a694e7298c3668a728ffb0d3464f86228fc3215c3f588150ffa20dc3f088468a7f2c74326853f16012dce2778da2901b20345b980089b9f41f41eb905298e7176c5c685bf16dd31ae6358c729a77243c44e8a311a76290253ed26b14f9372e68581a50561371e58085511695370e3b58dc1877e173a02dc05b203e1e3a57dcb4b16b22bec8a2914e8a5f14bc68b4d37a036074e0e98c9a88ef00a423b80ef0a6934866908e151a6e04dc72e4dbb827a37ca04bc6850232044404b4bc98d961b243478fb9207226b44848bc914a936d6365855692071a3c36486cb20a62fbc5238b91120629926c8c5cf1f4d363e93086249b1748d47f64d4d822204643428029077e362a04bc6a70d42025c2e780290cfa1414906409787be0f1c0a2809711f12cbe0f481e111a11c966a685ef03d223422f7cd4d113910962128725026e17ba326cb01165e27fc46a921b14e9108e211864d1a3135ee6bd8ec3029239125cccb9904ae194a6c5c119246d36064198fb722fd026e0d7809b015240026bfcb051b76276a22ec2af034a11726a9d28105512b6e6a98b01079e0f5456d4d5387a20f5456344bd9ef212f26a6c1e303c229aa0aac1551a7134a689390ff0c2d04fe09f8d751d8204f473a4ac98a96156c5644c7f8d7e2aaa566c58515992b56298834e95232bcc1e78ad493b30f441ea8ac290931a7c0078e1b1aa51f1e38181a88ea315c46c4442393b2052472c441d883a2a442178423085235fa215c8490c5910963a887c71c8d1076548842b084a10746c7442b9b0a10ac7b1447580fe11d213ac5c504e92a4663f8a91083e10846c84a919b16109c7b644bd957a2a4425e8aae91830d04080464da45634a2314d16b0c51056e46091330c9905162bd848c8287050c78b81451cd5050e0ad81431cd931361a08c4c98ff3d9c7af842d1b01096612c8c7f1a9a093477642599e12096477043fd809a0ff2128c2511a2536560258fb50cfa28142e382309ab302fc0638dca82ab36d475e413f827e05526a9c48f18ad2db67b38d910842095c7b64269804a006c08e42538d9a24ca128c2511b2a094c6a9425184d209445b68f2b0c2a3c8a60acc1517e1354e6a98d589b2b36246b386151b292e8e111822b174519362ac85491631191e3238f771e7a19347b64dbf96762e643124dbd88aa45526ddc26f123d2b8e25b8ae29b7301d403d84889b6b108475d41f7865e))) (q (q (ReplayFast.packedGroup 6 0xd261a484cf0bde197a1a4c1891e66166c6bf425980b60964301864d0a060c8a12cc49f04b223a46da864d16560d2430e85b50da234ea1a4c32308fa08641378a5a84b309641a443ff81ea45b4824926d074a05ec1ff856f099e197c85f865a87ff14dc0bd81b307fe180c3268649936a140e2ff87fa87ff096432688e1136a0ffc57d86d1121e27fc52f42598d92435c81c86cb1212170410c87e2836741240bd850303661d9c62180f522da1a9c93683a506061a6c3428c3b0bde197c24684d3200e0bcc12c45efa12e42fc12c41b381ea140c0f88949203605ec18191e90366000c30185e70bc6303c2868c1118862e5a0d9c0f5209237fc0bd83a51692140c18181b30bde0d2647081f10e4a388475b8ecd1afe0d24083826f10cd06ce1d28b4923d2310c47485e3197e06cc28685e723ba30422f7c0f50a0607c44a4901b139e15141a085ef0bce10f432445ef83e2222c2f28c0f1a21151618183531f7a188a281c0f5209205ec18191e90ade178c28685e7088a30448ee865a874323fc281891e84eb0c0c34d8cd90a1a13b20bdc17b01ea0c0c34d8c2304ea0e82286c94d025e406c1d3835287430c0c1c483350db6139c34d868513de08c61df886882f703d4181869b1846056c103817b0462013c4f782758abe2ae20bdc0f509ce0c0c34d8c23183e280c55c415b81ea0c0c34d8c2322da1a9c4f48691157103d6342869b01ea0c0c629839f0706442c8ec83530bee40746fe8cb881eb05ec181869b0d0a41240ad832d00960cac13a811d03ee007407a91a910b109d6195804b074a0c0c34d86850222472c3fe901104020e9c61283a11b2d056e82483a502f60c0c0ad85bb04ea0904318833f065e0e243344275a0921be40bd815b06061a6c34282750a1a1d9c580450d8606151213ac15b04ea05ec181869b0d0a2c0213ac17b06061a6c342850d04ea244a286c15b02f60ca4282c5812445140e90d88668693274422a89ec84a701342f3415ba0920e940bd83030d3604440ad857b0eba342c19488d90ffa0e9c1a482530eaa3092129c68506061a6c3ae8329074a21641208505003e332c3ee415b82f60464088904906061a6c342815b184a18c41d083a704a608f46cb4253a092056c318830302f604640888d4b23962e9c19485ef0fc1056e0bd86850d360c0c82483a502b60904013820b0a06342c12983a7086b1d543ea917e84a71f2c311415b860605ec530811123960ca429f85ef04a6056c4498d6b086a2fbc2868894886b31cc35d425382f60c0c08891cb065214fc2f7835514c210d412945ef82321a6c3428d0b1aa6140c5d491ce84a7094c5f7850d159114fe4be86228a1b07c436889b5121e22742f78a5f0432058c74244358d0a1a6c18181190222488c281850d0cfa10d428bc7e113850aae03c8075014e02c41554511803e00842e741b98d0a1da20bdcb6d02f60e0c883417b96da0c0c34d8685037219dc288817b0a7e339c1c483350a7607c428b875d051a3452413c2a3011e311a29fd0490df205ec82483a5060614fc2a2915d0ea640d48ee8caa8a8b1a6c34282c08a7f1a140dc86770a7e151441389cf0a2e144414681f11a29209e309882709e11f7692388f88a8b14fc0bd851103e237341e190d902b6182c324453fa09205ec181869b0d0a2c7416045178d362f540ec8d1682f706e433b817b0a2e339c8248631067e352a28bc17b064f19a4824417b83720c0c0bd8389066a2a0c10f822506061a6c34284eb1b0105ee0bd83270372137c481828d0a7e23841ff886d0ff617fc8a7905282f70c9c28881b90cee0c0c34d868509d641241d28517042a426c808891306aa05ec35d8bef1592151493c46bb8c061aea0bdc17b03e21f7412990828a2f06e4275817b064e07c428883030a2e303c460889311aa2fbc56482190a8a217445e48d598e621742a548c18a220c0c28b8c0f139e0d5419381b909d605ec0f887dd1182180c84148c19dfe094c46a48939242248a193c1b90cee0c0c34d86851126160482483a50bc6488c80883271225224e0dc84e909d6300c3f08f888f2718cc4ed42d78cee0c0c342891305ae0902288c5110ada224c4ed4647874e31d2288c56d06061a6c3428bce87ff246456e8adf146231944e84253a18e1b2c86b8dad1a8906e6181869b0d0a14449418b790372094c6738225209218cc460412d874e04b41a94253962a14420dcc3030d0a1444941893107fe1e4c3238b6d22da0e240dc86f9051a0bd46c580a11baa2d643018941127a094c49b41b986061a6c2f981b88a2324c432386850d360c0c33e85111f6a2c141128d5a960b184c1188041009e2c12288c3ff1262191c8b686a7071214445e2828d1a920e946c890991a921d4c3058b589b231a1434d83030cfa191c8b6838912621a9c2888bc5051a3f4c0f88d8b206a04cc68a4d8b851a09626a4cb6305ea2d625e2c69b0d0a082c8da81b887ff24c45b683ff178a35240f8828d209218c46c58ce707120d0429d8d149b170ffc8248c250c8e24c45e28d49051a07c434283032506209c1188c9f008234526a4c6850d360c0c5bc92831b16144c0278d9c978b0ffc8b68389162b41241d28c250c620e9c3aacbdf0b420bcc0598c4687ff24c432386850d360ffc7da8b1515061d5258ac69b0d0a0ffc7da89310c8e0c0c33e8dc10a25) (ReplayFast.packedGroup 6 0xd4a10fc6771b4a382a109c6770ce225ea0fbc4e707c6482c0f6c3f507c636ba0eec5a723be12c432b41b989ce27a457390fb2416046a0d9d1ab193e0d420d7c4a5046d06960858bd91fca1a4a0ccc0dd0561065e2c08e7c82c31a9c15841258682003a08ecd5307a602ac144411990023112089cbaf077904361fa83e31b5e02bc08c40f58d1e026e81e806382f62e8403140978d3621fa031c09707160c0c34d868501ea026c504910b220e05cc101815f00c620cc014409b812e319c07a809706061a6c3429049074a404404d810d06560d2c1a791cb074e49b408e8113043e342c16981a51d1a26fc010853110d1044e04d80970d360c0c08e80f520920e94808832b021a472c1a781130a6206e208ec0f520920e94808809b0656025c089810d044e06cc08e409ba0921a6c34281610136009465987cb0faa106204dc09701ea41241d2838b06061a1404d8225043e0b4c0cb894924da285c09289bf229a02ea0cbc69b1b01049603a80a72341026e04b809b0afa058407a9049074a0e2c181869b0d0a184c43488db09e225249368125032e104c26a923c832f028407586268137025c07a838b1a16026a0b0c09701ea41241d2901107160c0c34d86850612089c911849f02c2007409681971ad204bc93685df129a02ec0cc8191035e07fc0b69266835f06bc44584d5089906be2b784d5035e109483e41af8c06108a0cbc69b060603d48248227074a1a1421a4161812e03d41138161015e04920b0c0f5012e088c34d8303228e1a1467c8cd9058104761958223044e0c0c34d868519b2365446c85250239049603a80a703ea189a08ecbe905ad026e23c81af008e026a07ac09707160c0c19a80f52216065c685815e81eb025c1c58303066a0cf434d868501ea41241d28dcb05f2342c22e82f1032e067c1698b3717ea49b40ee40f5812e0e2c181833502060cf434d868520920e94633812502c2366408e867724b20f2407a88e916060c8c81c90fd13fe2fba07ac0f5140e414c87e8bef20fa373c1cd845504923c8207ac0f520a6138c87e411d824a016c5dc86850d360c0c33e809707160cd40898817023a2d84109833f0a5a188a0b0c09707160c0c19a8113021a178c5dc89c2824b025c633838b06060cd4081833d024a05842de86031b6a1b2486b90530d961c1c51541618d0a1a6c181867d09be025c633812507160cd4081833d0c061b2486b86cb17222a9a092c09707160c0c19a8113021a178c3ed89c2823b025c181833d07160cd4086869b0d0a19f441984f08233477405380b10166309c0fb40f597de373c55340978606025c1c1839f2216441c8248631175e200204bc0f50606025c08c90490c620cfc092825307120cbc1128161023a00748d441618d3617d46114125812e04648248631067e339c334411981ea0c0c04b811920923094092832b19c9049608c825301ea025c8248633081607fc612869b03e218c4112821f0d0a0c0c2e58ce703da0d040928c430ade3452092c0a707121d747ab86528233025c07a869b0232094c1c48307209225241d2926d184a090c46b8161024a479a129c327012d090e2968ad28233025c07a83030d361a1461185cd02320e241628c170b12056e03a91e70555046607a809706061a6c61185cd0d0a172c0ad811912ce029c8ee81f780c21d2a0bdc7db1771025e04b817b0402404c359417b82f6025c07a869b0d0a41241d282410b76273c19f8bad0c4505ee04b80f506061a6c61184e7041a17cc60c409781ea0c0c34d868502f6025c196832b069e04bc0fb8c2309ce081c12182271519090e195804b0d0a36540d9c0a723ba0184131412580ea26fa04bc17b012e16ec134904901ea0c0c34d8685024a36842e78015007e0134569827524da104c650923c824b05ec04b826901ea412493681250ece104a092c0970a0a025c0bd80f506060ca41a7812f04a6047204bc17b01ea1a6c34284e702322cdc04b83890eba354a04bc0f503e21a1482484e7166e49b4181869b184605ec4a48125074a06cc04b87cf0a22090c6558545068209643928835174a31ba121c0f506061a6c61181b30a22412404b817b0f9e07c434284e7166e252409285450682096439282430c16157c6508fa50d6a196212cc6031791090e75c8eb504863aba04bc1b3209203d493683a5129205ec194809723ba32ac1224097874a03d44a4830304b2025c00f8cd084b30c0c194834b0d4e03d4273869b18461a1412c850f06920efc00f85ce86930464181869b1a9a009c1fd8ca10cb509662af8c21048906ce07a817b02320444181869b18462cb428b417b81ea0c0c34d868502f606cc1c48335044a087c8248949074a49b468585811876096401083bf104e2cf212cc1ed0fb60ffa0f6c69b005214345b041b382f60c0c34d8685036608540f6861310d2137c1a4864d0c9209644748b2b0aa2414a12cc8e117e21e9c82986f709ee29043688b2b04b10d263018db5069109d64de852f06a507b607a8949036605ec1158275014e47740f6806107420ffe40a883b0fd6211c4dc884e874301d42158bba86931b2c38b86c9207217043f14259874224aa0d9c0f5209249b41d2894902f645b480d81b307fe096402d83490006182c3a98ccb0176035c32f434983e22f243268349188623a42678b2b0cbe425c85f85b91055)) (q (ReplayFast.packedGroup 6 0x3c1c06f86979aae099c78d4481996a38ca22ccbf9216907d63f381f4848f38bc68c82471c6911468db834a84cb19c47c6871b1c0e1a742f18d0d0bc2085411383cb07ce1bec34b826509021fe432d831708ae06a43278a21085211646e8872d15e227ac462845113151bee35087e900ca202c05586fb05591fa67e286d3801e1b4c19f8553072d1c6e34080950e363e1c33887f70bc11c6e04a857f071a1fa43b290c119b6003c006904c89f3138c8c044918dee13e21dbc3b708e2124438d808290db142c8f548678d362edc3f140c989ca032242ec22f18aa211e4238999043623c242ac56d245a15aa423c999126d20ae4158a14907704144fb4835880212a431c869b24be0e9467081f10482059c09689be90571b4454c482784de30bc85e481785c6069a2c8c6810d3a324418587f487e7171466d89170bc20fcc889923f0b21069e10b81a6846f19ec11b4815802a2152407d01508c520061148221005106b60d881ad01e249223fec8e712b6085c48542af8d4e0abc15882c919d9078e9288cf103c62992387c89b03c61c3c53447bd86ca273a39ac04f009236a2377c1e91259131e37787ed0ca50e6e53286c314fd0d6e10e87bc822f139c45684c7169615ec57384850f562abc3068c2100ba045c557805d18422d2c30683cb02060c541ad821b192a3234499872904d60b7c1cd87351aa1045e4ca811703e229ac5978d408ff707645ea47eb97ea3ed23f3c1cd039e188a3eec0b50fb91f8e4198d268fc32c6c3628a468fbb02a417d47db817227323d6c6510f591076898841c8fa32f7c7ab47b9a1ba02d47ca47b18312203a3d2c3d511c91d9e78f8d7904aa3d623aacdbf0d811c5e050819900d11c1e05587b88df30b343c746f19a42108c316816704ce093c09a8d1e8dcf387c69e81371cc51b6e0f181e114311b6629284148d77288c4518c3112d51ace87d811b236e253a343c30f1fb116a61f785e689db02cc057869b0b5201ec03b84690e5a1f9a20cc0b300421062198d19d00c50946001807b00f2094442b422b80c2049c825834a844708ac02582230c9213b2115c3030d0a0ccc198822304561a843248b608cdb414481f82ac8c270fb41ee86131821087e1f4821f0bc1193648082b086f32ebc8e483788c9746dc0148b611c0e1172324c6810cee19c42e383088c8710040148229138d189e45088a7119d0c268db83090051184e097850d10c209022fac22907ea179a2f9c6771f163df22f7c39f20790ffe33f83fe8193161406445ed8706322a22ec30f08b911fe3408d6b09ce280c2af900511fa3ed423f45cb9836323c691804f247d16ee33691310bc116e6674821e8b6b078445d45ab8bc2178c0278b608b370e1c705458984822fd492c43e187c20fcc8db43d384020f4a2a9d09d0136151a12cd10904b115463a3861d180a1e722a3d09d0d5d0d7e1ad835f12ad0d661ac8a6c81cf023c07342438d9e28e210cc2190485151610d821911d514f61af835b12b114be366862a8a4b43ec549451782c642ea286c30f241114165ea8fd30265140e87d8a6e878f0f1c23144fb822a0fac70544d18d9e256223cc3d508f110c61e8843109f50dc610e837088f31a347e78ddd0ef6160c36c84790c4912f62d88a0d0919127e25e8b5d15c62af224ccba91aa511f60258234869f0d3c07791ca88f318742f6445d89de222221ac949074a49b4215cccb06090ffe34d8f8687a746d45d586568793371469243bd816a02dc32143af80f222e21d0cff9075e0f0a1cdc095071a09745ba4383812a0e342bf8b27070606b2046c4d101190e2e50d913e870703c48f5437f804e409a1b8c37117e10d4607a835121ad047608e8da886a30d8c155868f013603d43478351061641141cf837f0d0641dc3c784b1073a412431885a121da2dcc0bb8db686ff0d4482286030d1e1b2c36490770b06414c81c86e714a90d4636590330c061b2476f86ff13590d260319030867b04245f1420f841e151a197c0251a1d04b6187812c865b1e94031432989d21bc2193cfc5001e1a6c7ff432387de340a183d2271a6507060e0849885f3160c2d542e78c3a416a16bc55b1569090e10d88ee84272764548416f86fe14f42a940f5991e0d8c07a410d825e13bc7fe40f58d1e412412180f5021a47a482285e30cf20be4307838d074a488c8ae89bb02e205bc6b240f58bce1a3c8249045021a090c07a86030d1e47a416b85370bc60fb431b821323ba1d2c223865a8427457433c83a50d02270c09680bb24ce037410982e685af057c16b410d9856411434d824301ea1a3c086838d24be47a467f856f06ce09648f387f918863bc20fbcbdf153504361218307021a17943ed821e821b4114183869b021a14dc89991fd03ed043634780f506ce0fd41f190450c061f6c8db8b810d361a04273810d061304bc42c43078486057c07a86030d1e310c16bc68f0d921b2c81890c714ca26b410b868712fd0216062808484870d8c121426997be266a121c26904861a3c6b5855d18690476022811c84d3411407a860304d20aae364917684d31a3c36486cb207240c47dc8a6514aa041434385c308aa1f4434989ad0f9a0e7c3d88cb6842704bc1b3821284b30e141cf8b0d220d094e270864a848703d434786af01ea180c6da868f20623ee40d29052847b02e47fd4237847a) (q (ReplayFast.packedGroup 6 0x13bc012801d0046049c2058041014a110409791b70e4e0d4c018836700c605b45c940378c022c1a019c10d20c202d4409403189621ad48e3402d8cb6165c2f14005949617fc52440018062355c00080051d6600cc0a14001800a3acc0f88037000a3acc0168f15000200c46ab8c5f18c228042bf84bd0a5639ac09b8e33033a1aa201bc02d087e3c52018c02d1e2a221401840358ade15f446e4031800a3acc01890b91c6500c678b80051d6604ec9278e6a800300147598001033638cc0188d57026e39ac019c02d144a3c52018c0051d6600040c7819b1c6606840d1802d1e2a1fe42258f17027619ac7354001800a3acc00081ef0142355c0028eb3039639ac09b88311c6500b60028eb303e200b40028eb30002066c71980311aae04dc22f8e6a80630284016c0051d66317c630802d1e2200cc7358031015e02dc0e680351aae050c09b8e33009a142c1dc843b11ee0ff420985230b8a217c079886c806b00b4788800118f900c6018800521ba3aca019c031000a3acc3dd8f1b000600b478880331c660014759834b077203e42288f17008605446ab4033805a3c4401880051d663c6c00183b9009a1eec2284031800200b47888c7d04c500b6000802d083610840348d56805b376c0028eb3005a00c401980af21b900ce0028eb3006611cc0628035051622a437986b7098619143dc4035800a3acc3dd8f0f0066355c0288473018a01b4000803502fe1e5437486f30d6e130c32282f71a020acc164871d038606fc7358e9301ee0d1a01ac00521523aca018c889005b376c0168041007e3b747198f1b0ba600c42398037006a1d5c22183d909e63c5a01ac0051d661bb43ca817f030a16647494033892e125478e8fdd1e3100b60008060800b00146ab802d1c66053478b844300630004034402d800a355c0009058800b077c02b814902ae214c7198f17000a14ac1a7400580ae077c0ab8f1704963c640a48e3310a603bc063867b0cf200146ed802d068a0c2c18683031e1e21b478880ef18be3184295813323b202bc7498183076e3c4c1e09247140a17e476e82d501023c0a002c05703be055c78b824b029238cc42980c700a200140e88e9303ae3c3c05a804500ea3c640dd80ef06160c3418191b70262046c0bf80331e060afc1b4803113be15c41e08f1280630da4037803106d201bc0b583990e26164a019c281053a00ca002c67910a6317c630852b17a90006053805f01b63acc0008ddb01a6355c002817f029238cc18180450d6500ce14f8ae4800b00046ed80d71e0e021478c80db1d66039478a85b3092a07ac00280d10e4100160008ddb019a035c78380851e32036c75980e51e2a017c06783ab068a3c3a000c0851e32036c75980e51e2a16cc24a81eb017a01b400284c10ede1db43b8907f0d5a00cc0678083000200d401681651dba355c0b68f0705c2021a019c0331c66036c75980a9101500160728f1508e60014788403381ca3c540428f1901b63acc2d9849503d602f4019818701aa3c44002872f010500160728f15015a11ac23780051e25036e06d80e104c503e607c852b178d0356239872f0f29033606a80d310a502165ef808501b63acc29385331e2e050473540859aae149c299814280bf029c056805f015603347598b9b1e0e021434b40cd810a355c06681571e2d021605480d301b6376c759808502fe061c0c187f71c6502160698ddb01ca3c541498f1108e6033478b80db1d6616dc06e8f0703d602f43ca86f30d6e0214264429381ba3c1c02f81eb01ca3c540568c5f18c20ee421e91c5082214b478d887f0c9e1964510424b9d661bec6ab40cd80be149c5ef805f81ca3c5478c805f0b663acc06d80e1111102163278f1a80bf3c6402f80851f8a3c4a042c0e51e2a125405480850ede2c2c83f80cd1e0e035c07080dd1bb63acc6ab846f196a38cc0ab88530fd23c5a066c0e51e2a317c63082b905760ad47878f1d1e0603346ed846f0dc63b7410182931e22013c5708d5701b6092c2408eb28527116c3ca857102fe0ddc749424b815a029c1dc843d0052104c2f880f2819b0b7c0698262810b07ac0728f15017a13042378ddb01ae0214783405f81ca3c5478c849503d6017c6ed80d301ae035478380851aae014475980e51e2a125405e876d0e8a055c4298e93019a3c5a02fc0e51e2a3c6424a81eb017a01b402f8e6b00a60714125405f815a02ac053805f1d66036c138888881a31adc042c0d11e35017e03680e51e2a3c6424a81eb0156017c28c842902ca01440008d5701ba3c1c2628f13010a0a2c149828f1dba24ec78144c580a2355c2d884431e361a64301884c885307ac0728f15017a02b43b684c108e611bc7888f1311ee16c478b843d02ae355a02fcf19037601b40728f15092a07ac05e805f04971c743b688950981017e0f580a718be31840288d5701ba20b402f883f0496102c20185311f6a0c220f5c0e51e2a07ac78b84291e3507ae20d80e51e2a02b462f8c611e3610b420f8d571e22037406980db077223dc6e88f071bb63acc209852b0a463c6432785b3037639ac02984c505720aec15a8f0f1e3a3c0c43f837503d513160728f15092a01b405e84c5112b11ac2378fc71e2507ae15a81eb1e05222634b8f06901705fc0c187f788663a4a3f4c52b17d11bee42981490a5234d471940e581ca) (ReplayFast.packedGroup 6 0x54408389470092050436589f9014a2784096814d043627c20a0c0491fee055a083c9ad233a055a024c55302ca060c0a0804913e6323c0a58c388093270430285e902a201240a08183138201745cc8ce102963542024c151042a064c4a38107030e05040c1871b071a47a42f391d10092479a0c9c107042a05044088ae8820f0854441819d135a060c02a89c103260f2c083805d110e428a0cec18300aa15544e041938bce05020c3c21711f5060e0b28151028220140964141828205920b5c21b05d609ac5c28728828326b44b189c113e205ac4a381410aa626b44f985bf0bfa086c7c189fb00ba05b447d83ff1106221c08285d907aa323402a8709100a05742a489e082db086c171879b1b6105065af8b9513f227044f889cb07a205ac4a3869b02da26b42a9860d043617743d4870d0e220c8402e810904d60154171857d028105b60b58883138227c44e583d1128e154c306821b0bba1ea43888105064105ae0b28553135a27041b2816b167207c4443805d1a7207fc0b6416b86ca27044f8860d0aa601541ea816b1e8905b661087bc82d70d9418185530d0a43641cb858b17120cca0b4cff7100a16ea0b2c9ad02af1b2c4fc415191c626b20a0c97311f504b64f0919d135a251c0968c8f042a05040a6412da33a251c4d68fdf13c220445cc8ff7029a085410b85e30bce23ec2e48c11088a18dc329865b05e22d7c096899a829b0cf402a414b80aa08540528fdf0f0e270429b81ff0aa60d944a381091d2e0f2c1e78c1b139601744f9860506ca01544a381091a32047c02585790e361d6a0a1c3e71fe2133c04241419fee480c0a08917098d05067fb89c1100a07fc02e89cb240627d44f3846308aa36242298605060e27ca09dc6cf0c5504661b38db2821b063c66640638aca43f42b2904900c63f140b440638aca40e42af856500c62b5c58c845509ca043404d8995207a046430e863312e2185c5a985830dbe1a3483b8695060227e208cc78f0c4a0e3c1cf858313f21504180814b0f22234438c8d7306da24ca086c5650b7a17049168b4a80c7157c2b286d114a21b0c3688565021a25840318a8a821b1b0c368810d0aca282c545889d10523dec6b9821f04f21e344878a75136e1b7c49c410d8b0a139436186d10abe15940828553151620a44d189b7073e03e683b839d04d21e3a07bc9c901e903c67e6839f061609d465d80fb0a7d03be3ff87de81cb47542f140db8616046206ad0950ca5034e069900b0fd9034e3f685a30b8e1792068cc3906cd033e71382551a0d03361948c92818f0d9c1a540c5815a01a2060c0b7015a02e40598fa905f502fe3fc81ac817b011407881930235021e1cf830b194502162f083c519e5020e3688054805b401c016406d804e006c11a4055a0a601b451c877901062bd40378af300aa24742009053147220e431b8fdf1d3a00fc254856919c218e44a489bf010901be037821b0ba22a543068a390d9e2be474e8055123a414c7ef8569152a20e421a926d12920fdc10989bf010e3bd2058c1ff0e2d020e1218af9147220e48d48082810f28e4043883901021de2043c06f010e28e457a8a9503fe181402e8d711ac20bac100863715f1021e0378e9d03fe28e411c8af5010b2a5402e860520a6015448e88391fbe35c42b482eb15f2196c93684350e720ecc0b340838d8a2bf2037d053048601ba040d1a91d3901be0378af880ab015451c406f807e3a7202acaf720a601542a9881700db46744ba40558ef20a2c6d589d720a60b8c74e88af03c207c441c803f065a0e7c311878f152a25d408f839d133601740828e0501ba341201fc839007e46a457a403f80aa2bcc8ae8d9f158620e4254863b0bd200fc48e860f080218dc035c12d09aa0c1202aca39233a25d402a86e113ad01562e885e9014a19fc34d88391f8217fc83b839f14220e743c7811f03e2141426a899b189a108a01fcaf710721e1c1aa803f15ea3b142e184a90c3a2bdc235828b233a28e44ba82e3042e47946d588af023e07c403f81051c0a3b6c17e8008807f3f7c21d8c1a806f00dc3638037036a0d9c357803f043208bc779403f953e00de17a82d1045e211c35791e2800301ac01b855300020294205860314fa17ac02a803f072e017c340826304aa35dc036861311861e5c5b8844c80db081456a8fb480d700dc01f82630aa635d41cb840b00be0154111850d0f2e183c1a5847f0f76218c76081491c85015601b8553000200fc28c807700f201ac03a807b000637a46ba8f311e8e3a6c05f82bd04c601540368e751ea606f40768b7c80ab00fc01b8553000201e40018f31057a35d403a8de9017e01dc74d807b1e8e0154052851904c601b4128852b0a663d3c7a8855b038101b62a9807b00063d1c03a8de9016602c420580a50c7e230c0608f4b08de206c3658836806f102c02f90110162080430985e100be00fc2a98397202202c411180b50402404c5d78bab014a47ec324812f008e012c1148a0300da01bc3018a7d0c0200dc4cf89410212002471b828f1c7901be2a98de91e863cd47988e43180e216c0bf8b1f068e3a6a036d1b50ca9017e02f80a52079017e02f85e30b92323c01f80a500c618dc02b405f814a412202bc367048900fe01f843d0bcd014617c8673224100fe01f804100c2029c4e1843d0bc100fe093850d0886))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c17883568253180c18182ff0aa6257c5408a0f0369032e27380cd06060c3411990e506160a5c0ff81c700ee0a542a980cb04d103361858077061a062c27380cd023a1452066c55306060c2c03b835104d20a54186818b023a36a458789ef0ff2032e06583670e4a0554383862881970c3418583030cea154c0c584e70d060d5c12f91cf05aa083c05a80b90e0e04a42d2865706ce127c7a040938af648340498ca90052046c1e091a480ef0a64186830f00ee01d4065407785320c3418780cb00ee0c0c186829903160a4a03bc077061e19d40c5866303d901de181830b061a0c3c14d80cd053a3f7c0108076853b0c34185818b23ce0c0c14c8232819b062c273857b019a1ebc0e38da885371a0c33a818b0a0e1aa203bc30f06160c0c33a8553031607b405783670cda01da14cc30d0616062c39a40938316139c04983f1009636a214bc18b09ce2b9c2be873513de0c9408e42958cea497c0f8429384662c3a147c7251d5a34e41308ec083331fe40cc806485030f6c6b64269954625ac4e28aaf1076228a0dcc8771c2d00be09781b909de35740198025080e10e413486830d4600bc7d8848b0502224406b865b24dd0a06351845d004a3ec424586a50cfe075400e8281011e02ec5bb837d1a6d0a0601e865a84d3102c0dc803308ba381c65941b980be06de0198025002e007401186810bbe192a088c12f061e008c08c8bcc80670444019812f0046102c18781b7014a04620dbc12f061e2ac41a64033822204bc0db8023080e13bc2058d5d061e0cc401941b78222157c2b1809b023d044601281b707fa31ec45281110d0615ec0dc801700ce09a413ac80506cd09be46486090e1d09a6277830f0aa614341cb8cb8836f005c03384ef025e0c3c01285530d0206dc430850d072e452c92c41b78d02005c097830f004a00740118269023e06dc1f7847711160c9c1fc4269802e13bc1878025003a008c1348477065e0c9c8a5426986ca443a0f9c07f216a2e52010c021235249b413485fb0826171c2f041978a064132010c94904d20cc434d801f00f2005400e802100f6029c00181970f5e09bc8f781f302461f947128e4f1c7621c430a87150c663952137c0a7002a007c1d28269066201940f782f3191e09043a54197814e09a4785817b014e0cc434d880503ea47746a3818b032d01de001807b00f201dc382836b1e8d09a6052833106ce0002131c2492489095668482491a0d094633f824b8d361f8a121c11f014242e40d642399b8a15e2114c109193103e62928410810b03e4114913319aa0fa43638a1f245a306c2e384cd010903e616b86c7045203e411c8d7318fd08e607c868f0aa6180c0af88930d7a1afc5558331071503e650f868f0c06152c35f8aab066244fc11c889306e21af41cf8d6301f108e6198913f0aa607dc37f86bc83ef0e14885839f220e41dc0ea81f70f1d08b6198822e84531a3c1464223a17a041a10fc99b0176353c3c74219859e1be210bc7e7210d03ae3f380ea80172cc40054213919a1b4444c4205809e1da2100c2ef0c7619520c7c6cd00fd0436086818f1f7507be00f8015045907ae9368949074a02ea0efc6d1020d074636288408397042c0e1c21b06421764248874283830cfc91041bf8d9a01520dec21b242d06ee92f886323d61792086c1c9021906be2fe843083430aac83e419d922e0c8a0c9c67b04e906361c689ba82270cec0894187a3b619520c2c6c516a9060e14d8655035e196a0b2c2150dad027628383f680ff25645da807d80fa256403f88070bd2027430086050bfe264c4b4898d080218dc362899722ba01aa0a1c0a5028502767cb895900fe40c40b283ff030625a47fb8cb103e202720c1d03100fe05941ff85e90306260c0c2898d031a061c02a418d92ca11e20c3c41b0af61b620c2c183083640c403f816507fe13444c985e912b2201c66d8643187232c441a418382ca13444c9807f100e10d20b2c95d12de13444c9807f0bd2201c0b284a90802119431c874f00d625a4670805d1b1211544c3406b874a01ac307416592ba25bc818898d02ca0154616898682cb256403f8d73196207c44ae896f130e432c22a8ece813b015408f862f1c4901fe4ac8bb500b7016c03ec98f100e46a47cb405b80fa26347cb9033132a059402d815f00fe25a4302809d100a015408f8ce10c5e37da04ec5e90b7501fe476896f10de01fc81989951fee015408f862f00120274332926680b740cc4ca88070952187434d895d0b8617a4476867f020e016c13786190f661b7c395818313061a340c289691fee0154270869505fe1f8a0c2c68d2161060e052896919c2181402e8d6682cb40cc4ca8807095218e42f48cdb1b3e104a03ec07d12de0594083815f10de25742e188ed12b217fc30f416592ba0594476407d9f2e2574819899511da01f48c5818280fb2574476807d0307041c0b2cc6512b101f681989951f8225742e1867f11da201c1cf907712b21e3c8c9839d0bfe0a640b28ccb00fa197a0b2c39f0616448c310910a8187346c5594039843a1704180826f216a24fc65e87410e7600e40c686df0e8e0a5c14a86190c361e74061818508e20b1c24d81bf20e5055e1378553217a209c2a8873a82a32fac907836c8297108c1a08d7a806b00d40f841419ce235c409b8e3e825b336c3214107935a) (ReplayFast.packedGroup 6 0xfc303816b0195043e02e860d086e06f43ac403f81da00fc066cb290da2297202dc7ef184900fe1d8915f007e062487e8ff70f0e0d54052833100b6255c5228a3718ba01bc4d5405b86621b4403e8b23161201540a680cd043a041c0fb8924807f2e74098812f21fa0cc401f89570da2016a01fcff7021e00fc3688a36821f1e1c1aa80a5027e1b44066810f020d04fe5228c5d021e26aa098c8210da2210a097c793023904a6200900305aa0bbc32a411d8802457408dc63700d5045e48d8aef034e2752087c39f0042188c8ae839d0b4103b636780ca819b1b4462e8b0881971b3452a409388b2014203bc175064101be1cf9077073a4492033c083146d015e0f4805480a7128c8fb40518bfe41ea027c11f03e21c940dc404d8376402a025c055021201fa01cc3310d1e0d8402586cb1f72208c412833100fe0a2c0af8a67020e170401c815680970a2c2e8817f0aa6180c36586c9208a0cc403f892d045e1e6c1a887cd008e14dc53380850b820d74081810b090a01ba023c6030aa61a4c330865d17f50116111807e80871b0c44f403b98d61b9a01ac8b5055100ce0c5926d1f4500be87182b080270cc4360401189ce01dc033801100261eac01783db0066118c007869b006a3ffc6ae4035809e154c0948341045500ce008868300ee019c009802f09ce102c118402f89ce1a0c6e4869f0816100c43440138d06139c03b80670022004c402802f10d2026c1bf402f8c1600ae0ff81a880270044033880500ee139c3418013184600cc01a802b044a013c0258041008e27bc1f88e0b078e154c1b381f1245214a47f48b6b18b21c0c0178f44806b201404d84e70d06004c0338737002100ce2738067002601dc341803b184500be6ba8de91ea23d1c74d8d59076d004e0088553081a103c7e291cd03fe0e5c19f8cfa8023019c03b84e70d0600cc008801f00ea14441c9867c802300cc008802f12ee0f6c27384fb0026043c19b88050aa61a0c0148035175e082c1b38c69072d00d6008802f12ee0cdc402843d00ad00ce2058010805f0044009855f0f5601dc0c584e7005e143c57383db0066033419887cf0086308c01a80510b9a335c0ad404383161a7408e8d53220a09ec00791f90682357201ac7ab00ce01dc0c584e70d06032c611402f8022004c3d5806700ee062c27386830d3e308c049827f08160f142e740138abe1eac03380770316139c3418691050235b464e8e8f0d3e0fac0178b0f153a032a008c067100a062c009855309ce004470589ef195200d41a8872521b63bac75d8ec10ba63ab2008c045031601dc0098335100a154c273868300221a7c2bd857d0a0e2de40f883510b5e1c940218eeb1d7e1aec760842f1a7100460c58013100a154c341801105621fe402686a88023062c03385530d06014c3fc83bb0d520e5c008833f001d014e0c5804500ce1a0c3548c5b0ce20e4c86485f90ed63f14440848a809b3bac1cb4045831601143ae801300ce201402640458026139c02985150d3e0112029c01300ce201403b8053009b182c02640538d06370c611404d8316139c34f81a90a2a010c0cc40458026019c03b818b09ce1a0c6118dc31c1620cc065403b906603b2009c067100a01dc0c584e70d060134009801900360b140228da9072643b42e78cb906ce48a2009c06700ee139c3418013184600ec02980ed841632e42e74053807601dc0098c23009a062c58788052452014c4b3836680a7013403b8013184600ec0c586830b9a31c43b1403b80ee004c3418832802701340c58199022e019c40285190d3a0a1c1d682770076014c08d8027076a36a48558e0903ce30f40768701002607ec0fe82dd21920ba208dc553072e1a6c08d812f1f62003c19f90610062004425186570f8d04be13b8553072e2ffc2348fc5038a003c172833f00220c5a08dc2770aa60e5c28c85e91f8a003c19f908b05ba00440f381fb062e0adc11d411783162c3c03b84e70a1614d41dc84ad238a014434d906123990146273868318462f944d08032809b062c5878067100a01dc2a984e70d0604bc098811b0a1601340cc812918460efc5f283fb00522ea4106887d18b605f457580cd0f9e182c1a0837b116647140288107022e3a9c2ae88a10db62ef2094cfc5027d046e273811b0d3e14ac287411b8252062c273868302361d74049c0930239046e0948131025e062c4028553036a1f3c7e1811b008a0ac466f81ed0af60d4414741ed83162ff20dac3430682036a09fc125072d04a6273852b186504562bd8d9a80cf019c08a818b161e04a409781ed0bcd04a60c5807700ce308c094888b027e141c73e413f8bce045611381148253350c08ac275000201dc0338c230b92139c8a585c70d06216409781150bea0c2208ac0151581019e2a986710d3e3e2c1d491f30d3e0ea43388f8b022a003c19f806719f50456132880e819b00cc08d40cb8b9e21a4049c019093101de04980770cf21782049c09300ee0c3c186830b06060334065855f1ada25dc14b811a819b024c03b830f061a0c2c18184e70ac20a5c62089ee8197024c0658303052a062c3ec830d061e139c03b8e0b022a00a42be8da7186614ac206860b06ce04fa049c077061e0c3418583030125032e186830b0606139c06682150466071c14b90e5019604a45b28155861a0c2c181818b03d6)) (q (ReplayFast.packedGroup 6 0x45fa065c73d019504fe03f90b5020d026657591b90a8500be67582d5003202640174083827e04c40aa81df18ba020a0aac1df02621b444258155030a04746b98aa919e2232c2a4810500ba1c2c85e415581ee06120a6c10502b904fe09889b1029a04fc1808a650e7a1c7c85a90bd042a040c0828d6b195a225c50e8a2f0afa12dc2f391d314f20f2c1c6911922fa241a09fca6513620c543e6803914fa3fdc3618a1d14fe1b9407b813f112d053662e8080828f147c08f8be0828b22140b3413f9ae60e3461c9137023904c652586d11625045e06090ae822700840fb410f870a1a7464440fb8106020604081bf147d02060878a3b1d3a020451e881d01ee047407d9052821f3a7419889530436414c2a98055010228f48ce895300a21ea438890b5134e043c54483850616020412c839f221641dc7ef81130f320d4a087d19d12a6154c0408a3d00a21ea438890b5134e057c3c583208103207404040fb903a284c302810f0662254c51d821b00ba17a407d8a27074a0cc47ef8569129207ac21a8cd1045e03746a8410f9fbe00842b440fb942601542ac84b70662254c07d8a3b004236fa07dc915021d03de010833119a61a04334824a81e3015403f810702121272077c3a7096a188a073d0c717b5035606a865481971b240f9404f8d5e0d9c02740bb8f0e013a023c0212406011c9138d26810b19446c7878e808f00ac9018410805718e465787d4800302ec000868f03ee40f2000c02b008e000418a80850e36172a015c0470aa600e43e6873d01ea085418c802b00021a3c17f85c50d02306c81e80e50d361fd2042c085042a323a042c02b0002011c2a980390f9a1cf485a816f062a1ddc301868f06320c8433380ef0d8e0b0c8d48c1b0b2a159c2cf83cb1ee613d48d6402b8002011c18a85cb008e154c01c87cd0e7a171407b8215216a2ecc34082210be600ac34f911d0cf900ae2e280f704420854000804700721f3439e86030be600ac2e286810aa63244042867c8177011c00083150b95021633d82ff063a1452000c04700020c548424047813640ca01cc6030aa61afc36586c9185629b419883a500fe0214010926d1292298c01c89090022015405d8047034a08540c68fb881771b24365802114c600e448480110aad021636486030aa61b2c5238689010a1a4a038c6831f6a081423e8512800317142f08553191e10f41cb83dd0002000c1f691b72296102c2e286810876039c03889128003171405d80010aa60fa47a7869908160a32000c6990aa600040658ff11f8e3d1c0788f4b0bee102c2028ca70b8a1a048ad8f45089a11b40208837236e244a078c5c50fe1032e00085530b8a2fb43f884051fe23f1c60d843b087a171465386810d3211341f680cb23823044073c0fb01e6051a065c0791a26215a000c0010b8a154c0428f4f017710ec2f040a7844e179a04dd19d0135028e82681c119f501f62588e7880b729dc6958a4280930ec43618272807f17443558331007e032c20d8049045e019c2a2805a80cf18c43c3833f1fbe309429380f080b7016c02486ab007e01f403382df083636fc2fd800b0f0e0d544028ef506160f5408b406780b60b7c355803f066226242fe8acf0f521c342a9805d04d5016e02486ab007e0cc42e880a30bfa016c4ab88eb045e1514053405b866201242a2878706aa1aac01f80a30bfa019c02d87a90e22106c18c82ff00171a6c33f800b1b7d028e03383311312028c02483310ba22964493821d045e029e1718eee81471aac01f807d00cf3f7c03386ab0196309431986590a4e468a033c6ab0196019c047c7c91849019e1d386ab007e106c7868dbe80b72fc45998bcb1251012602483ff0aea012404786ab01960ffc34d867f00b62bac152865a80b71aac01f841b019604c48d4805b002236fa02dc08f0d56032c02483ff026246a4198869b0ba219fc02d8cc317a5016e35580cb0262016c0e987e7235200fc033807d0d561e9401f408f8d56032c02483ff0262016c0e987e7016e00fc19885d1011e028c2ba80a7101a0f5403340a786620ffc05189dd20c6146c35387ad07920ac2051c1970289023e35580cb026246a401f841b0bf501f62fe813e80b71aac0658049007e106c2e8805b0996346a02dc3ff0662016c10089bf199602ec0738657011e028c32f804104b9016e4df83310d36163c4808ccb0cbe1d74158837f219e146a024c0a700b6449435580cb007e106c1988787067e03c4024807c81e330943198b8280931aac198806f06be00fc10d814d0d5600fc20d804880b7029c35580cb007e106c198805b06be01f4037821b029a01263d48711216a26ac368804880fb260403e8989035e25b2053c6ab0196029c34d801103161d9410085810d56032c0c5926d12921aac06583310ba2274c8d4821f137e063404583d306fe00bc15690470b9e03c2053c1750d361aac065803f083617448b5815b014e46a40b580d900661c1c198867f0f0e40440ab815506fe064c434417d84be2fd414441758d5600fc065841b0bae004412b41578672106c34d867f02ae2a920b5c41b04ad056e26c8f570fa9055e1cf83310d3649b40c587390eca13645b7858101b20ac46e28239128905368c1814d07a22b420a6cb8d23062cca09fcb250da22962065c0cd01960ec4198818e819700fc066855300ba) (ReplayFast.packedGroup 6 0x1f4c1a540cb88c22eac16586830d0a090400c8023024200f406886030195034601e86810cfe1a144238bd68197154c1658ca506863f8421140c1986a1ec400d8aac807303ec81c80390f0e3f7c0f88871066221cc08f8991074a14dc1aa867f000625742e8869b04360c84707874306fe371437b91a909ee404426f85ff243e051a01cc33112ba084c0858871023e07c471240318d1e40e401880390f9a1e84301868f06622fc4035c21b206100c686b868f20921a3c19880f700420e9400b806b006200ac31183a7085502ee1c6914d188d022e1d2838d03d649b44a482f1011630dc0c640a78b7e170c5b340a3810214e452840998c5a04dc5e0814080fb24b409f405f8ada1072016c6d10101006e016805f19c61e1c8ce8fdf19a601f42b18ce10036131c34085c501462eda03ed19d00be00b403e8979146a172c60d917b191d01f68ce802d00fa172c06d8c1a80fb00b48ce8cd300be40d407b807d11fa04cc1a982cd0fa646c406a407d9fbe017c0168ce301ee01f48578c390b522dba041c6d1163501f62f38445215d017e7ef802d01ee196c32a84a5233a334c02f80a5088a179c60d85e111fa081c8e383bd026618dc1a9405f805a467432d888500be034c0168cd30d020fcc60d85c508f61b4c5db405f805a017c2e58c1b191e1584804405f805a03dc0c3401b8036402c9018cdb23a100b601685c51fbe171c02f80bb01a215a2023c4af137d00b602385e3005a0a842f0818b0d4201f40728681187219f49018d0d23fe46da03ed11b1871011e2f1802d0542196c89a85e0805b00b402385e10bc63f7c16c807d1872050c222815b0ca61d9435886d280fb011c3c381f1005a178c113811f0bc20b647ef80e508021a040db808319ba099409680af0fca03a47008e25027a3462016c0470bc6178490188051fee343488d802d00fa1d947ef87870cea13b470384630a162004092810080fb17842838fde808f030438d85e3044e03942f0840105b244dc03e9203100a3fdc0238c5124be15f443c81f91032118c13b800f026a3cb4142407d8bc6089c89b871b0106178c2f082d9044e151c10a807d0d0230e47ef83dd0c1e1e5c22285370cb6118c17882a30da619f407980ff02f207d45af80990dd63a7204cc77f0e2242d474340838bc20394052877280fb02ec02a80c1020e01f42f185e1042a089c1e5807f0a8e42d43a18fdf0dee14dc640407d8182171409480cb00fa0cc46068389044e2ba40538099181501f6065878706aa3f7c29b80bb0182041c03f808303160e34047807c810702ec06586711cfa020c89b858081071e1c05d80c100fe0d547ef85370b8a16f4083805500be15a404180f10796179c10a90b50e7603d408e87e081eb1a3412940d199ee4a3202fc5c50b8e017a065c5c50b8e050c26340c1a33a000205dcff7100a480c34087871fbe05a42e28c1b1a46245c27f833b067e118c007867c811f01542708109177e42f203ec07d0da2041c45d810503c24844584407d948e26a4447807d042a179c7ef83cb0a6e129c0408ff70dca20aa03eca29149a0c5400b89a9148e42d43a086c30dbe294c6128625026218743f98a4480d700041b1803901ea1f3410a80ca80c340f400b8401184a00843ea8637006201ac2dd40318832316400bc401002e00c405780b5016e07640ed8061202e003c03e86810b56031c2e2824080fb3f7c290914b10250186030859e80630184018807d0b4d00c60308031081e1692018c0610002005c200808f1fbe18dc2948353207e00c432a408fa07a0186010800102521a6c0308681017617148d48c8f0c62023c6a580e5226e14ec5ea81f1067e495c09c40bb802e1a0412540b9815e12a2030c0610bc6062c64785c70f9501f625180c103b901860c582a10cb6195425180b90b8a3784150865b0946405c150865b094602e42e2807d00c2062c2ef82a70d4e12343e840b98bc20a8432d818b24a901f60c582a10cb6128c05785a080c3100408d4017802e008400b8061235212a401884010cf2080412080e5025e46dc0d9920301a1018600b802b015e00842d04017802e02bc05985a4802f19e407285e10d0201848b7801718fa01f405c83670f2e46dc9018c38817319e43c3885502b101f633c86750ff5018681e867901ca178405291b707c210340c382f11eae045a00bc1cf00fa477c32940018d3a1004340800119ea0c2c2d585c70b8a005c400811100bf029426340178002017c67a868108020c2c34e81570b55000600b85e100c2000469180610b7500061c2840100020c2c1bc40018bc603942f0869d08021a042a98cf5061600048a58c910b222dec07f871b06e60cfc05d4061802e178405c806101b7102447b8fde8173005c2f083dd01ca178c089838501721ed4307912d02e6060c7df40b9802e48b4463810f00c3044c81e4017802e018434e86810b8a19dc33c837b04fa496406d40618cf2005c62283851dce044c0b9860f0b7242b200bc3850cf23b9c089806104f202e400b860f215902e6089815500c209e434e91ef0b8a02dc05c83850cf23b9c2e389c302e63efc0c191d109aa33ca030c11302aa02b4340899d0172171433c8677070a1a74200925902ba0d9c08c91cb1fd2005c7df8061030609120aec15702b73fdc0a1858082af17142e384c682ab19e42e2869d0d02))) (q (q (ReplayFast.packedGroup 6 0x2fbc073908f08ea0682051c01f1996135406f899b1eae189204fc17f007d007e049801f02f63f7c225881481270cc4089838513a5007e84a8015003e0cc43a58235003605ea01ac10f006900de7e9803680f702940048331205633ca035c0d30285019e10e90b50e821cec36f87470602054202cc0050da20562019c1750bfa0552004cbf3235218cc01980671fee006c2f483310c8a01e400a801d00ea01ec00181c70242481c3f28e2f1c9e395471d8009052207f402c406782f618cc31891a7184900ce8d4806702f5004e00980c1207a4124198903102f601ac10a821d01ce004482983d5207200cc3118c25071e17bc0be85fd19061e7c3a38071007d00ce34d818b01a249b42ce89bf00660aa4241826d0cae030c173406ba07240f419886af209201ac7e08d552062004c060860d141e0bfc2f780c70c6208241204031a07a0cc4018406ba072055c01f903d066240c4824806b02fa18c41c780710e921cfc0514071a07a0cc4818815706021a6c28b836d211e039c076802080d740f419890310602004c06085fd0d5e283a009c03f081605f481e83312062004c3d9872300a1004e0389049207a428430e9039081605f4198903100d6449c227801302ae1abc049401380e2412481e90a10ea640e4267801320a60cc4818806b1aaa022484790b7079636e424480d7133501c60099053081605f42df903d066240c403581730bb604248464013881605f481e83312062412434d806b0ba2018c00884e7002601c407381a10176188c31285351f8e0b6c81c861d03ae11540c187f31df23bec00187b30b5a135439f872306c204fc63c8ef706b609e404f8a86817740f42c1801303420cc4205817d206201ac81c845501762b3c3cf87a91fc61c4435790210ae502ee20585ff02f901ae81e833100d5028e35790b48043068481e83310d3641246b99053007e138c81c80a3025205a408e8bef0042005c1d283a7007a061405d411da07a0cc41b090532062055c18087330341028e368903d209235cc82981a12072057401f9157018246a40be85c309c635cc09483a701160474650800501462fbc061894282af077c0ab4187896e0302018c0fb09c60f5427c9185006240c20c2c7d502f626fa0c1cc1502ff11540d04155983a1e9c37a86f722fa05548699178806300c445b4129806204a2053c031014d013e018804e814700c405140638062018a0bec03114f905d60188a9682e700c46e7416f806234a20b5c03106dd05a6018884e82bb00c4414415b8062278a0acc0311631055e01889b682ab00c4563415380622b2a0a3c03113a104561cf8623073a18c4185869b188a044c6fe811502ed050e8728232828307345cf864c827b032c67741399d2a3a641268d30826f2d1400d8b5082630f3c060412f89ca3f5434687c4825b008c1e641298c62188c3c78a7d0b061874663406f9a5a15c46be40058aa604a40978a49233a255409680051f3a294c52686ff00de26a2096c12d149e207c8d48f9e825f04a400d8a4f025b1b345234129a4fe294201ec03d02f9049601e8204806b00f401a411b807a219a08cc03d1549045e01e87ea822b00f43434111807a1622087c03d166d025e01e8096821700f41604105807a2112080c03d0ba901ce01e807281eb00f465c40f3807a2eda078c03d24b103b601e8f8681d300f43a640e5807a41ba070c03d1575034e01e8fb481a300f43544037807a19f2009c0e101a60344267803701a2133c00940e187ca15ec3d78ff701c203945d18366806f00dc2b28fdf006d03961f285e681c31eac0ce40d381a2133c069833116ee159459a40d381a210fc06940db807a2672069c3e50786034c08a83a081a70ca444640d187ca15ec7e28486819b128407c403180624112058c38d0161032e1f183f5236d02fe2ac80c0811300f461f404989720302020c3d5018100fe024804122c2006c5c7803f22c1012602091610036295c01fc03f0091010607680cc805300f41cf8623073a358c3c7899b0c7218c41d2830b0d3a1d74665865f231a022447c83df0b4200f46b1830b16e643b40438211005100f606986810d4a1a1401e8041045e23d4101853a807b02fc06580d3007a1a8c34086a50cfe1a14068844b0892196c05082b1091e036c4238ac501d1034606881530196034c01e86810d4a19fc3428c4f108e028415840d181a61a8c35286830d0a090c01e86a501ca0ac406586810cfe1a1406840bf81e2032c069803d0d461a04352867f0d061a140ff87f9017e0ac443b80e101a103c663180d281cb028406940e18d061a1408f40d3872a0bb45c58ca5007a099c642403d807a032e33f86850d5e0e543018ca4807b19fc06986810d0a032c01e88468197034c065803d807a0bec33f868505960d9c07240cb8cfe1a1406586810d0608bc146856b189d034e07080dd015219fc34286af019619fc342836718522f0c0a480d317d222c2074c6810cfe124a069c0d317ed032e337867f0d0a032c16682cb018d032e2a980cb007a3f843408685045e19fc1b38bd718521bbc3fe40cb8aa6032c340867f0d0a102c381927481cb19bc166834a81b71a0433f868510b9032e17680cb0d0219fc3428b6324e9034e5c5813d185103464238bd08197032c33f8553007a1a04342822f17ae0d9c3fe80d101c21bbc61440d18cde) (ReplayFast.packedGroup 6 0x202045c7870015021e0058ff70036135a042c3390c45008e0988023198101ee7518f710ae23daa03cc805001501c60e785a480db361c2b88d8c80a7014c53940678956315a032cd930ea234c2001c3e90aa643644028d230006446c1f783e30196452c1cb833f08c6003a030d11b0015017e7ef800a80bb002c402925480b31b14002405380023eb201ec421018100e621680c0806f017406040338c0a0302018c60d018100be20f80c0805b109c060402b897e0302014c5490181008e2a680c080431844060401f865608e200cc0190e69007600d801e802f04dc0be40158aa61bfa009c4a10fad00462a9816c801740f4000904880130f44060400180120cc40008553007e004c00d801712ba008400a800b00720072005c0090002154c009801b002e0084005865b1fbe00ac00887d680430cc44ae8a71006e1b444868a79136601445fc91be803b014c57f401580020e9434d80151ae601e4045803c802f00040098fdf0036002c1d280090662005c00e9047045e404400a865b03e223240a2401d8042004c3c38fdf00160e94004869b003900860098fdf0016221432d401d8e9603c419d86770235005e005865b0026005c00d8331045e1e1c7ef800b074a002434d883d067e03c400e85210c4500760098fdf110a005c00d8331045e002c1d2800900521a6c088874a802f000400583a506621a6c32d8217002e351c6b9808b007a005200bc00100261e1c7ef800b0cb6085c442801b074a00241988d37002e37148088faf0aa6059c31681e310d617fc37f8139110e060443d40178016196c00b80131fbe00ac00482a903161f5a00bc00100263f7c004820f05a6084408d40158002004c005865b042e006c198869b071a351c6b9808b170e045c1ab40138002154c81c801517de004c1a4815700ce039a009c3312062002c32a861d207200240be85c3007e0004009838f0c46160c00e80170006008c0548949005a0c04010802f02d6058c097857702a50086000801d0041005e00e800100260e3c31185830016195430e9039002a2fbc198800902fa170c01f83a50aa61a6c0188215075e038c011894903aa00b400b8d73007a2e1a016c10702b603240a3401d8002004c1c786230b06002c32d9039002a2fbc004817d007e134c6098753003a34dc72d80c10bfa055c00bc5c30602005c0b1908e802f3a640978e9107560012009c009001600fc00085530026005c3118023129200b43a98b3a805b002c32a861d000240e400a803f001200b40b787b70e3201c2016c09f2071008e005865b096600ac00a8bef207200240be803f074a334426a85a10182004401940178002154c01f800b0026196c81c801517de0cc4004817d194203042fe821b0061005607b833100c1004e94583af181205940b5400b8662002c00d80f7002e00ac178862302f6191a005c03f00020e942a983310026002c00a8fdf045e14dc7f0909505e60374011802d01f6042402c86fd020d01665ee86d1060226ba029c9fd06362d1a01bc10714ce2d3c636892e805b086c016810700aa0c0418f402d8da202041148be680473f7c29b8331007e0e94004869b00fe25744048023018202940888bdf0ebd008e600802c802b002c5f7800120720cc42a98014801700042a9800906620bc400e800b006d0076198818b13a607aa005cfdf05e200ac004800b0c8e188c01182f10056002c00983a50d36002408889bf1abe1eb47ef856903ea01ec00e804f977a108c0278149026a34741248d1e809f09541308dba803b0024198837f19e5002e00983a50d36002408882f103ea0cc40e38d470f82002a009c013002200042a980090662007401bc17d17de40e42ff81570dfe40c2018c157129640c2009c03117de004c027803700560212027c3a5213100de0188009006e0024031876115b61f5201bc05f018100c60048fdf00533fdc2b08dbe803b3fdc6df401582ae039c03390308017005400e812300061f9412340018016024c00086530c72196c4df8d5503ed008e2218b40803f009c00c8cfd0ed5002e83b839d0016008c00f84dd010d007e1cf9077004e1e3c185800908ce0d4a005c39f000241dc1ce815f01ee002434d8df1006e4382000c0090d36000400580f7073e0c2c83b837302be0e7401b400b822a08040008009005607dc6aa9011031900060058001061605c2000c01f070a002c6aa80b70d3600a43ae916b010a00fc34d83850eba0e8c19880011aaa1954311861d0012160c7fb817d2072029c0d0897100b100a600583a3003e036c05b8d5500121e3c32885810ea6105a00fc0f70012002c6aa8029003e0cc43a5806d1a4d00a600586510171007e00580af0f5a002c1d180a9016a057c84b801f1fbe188c0e9844b24662c8403290070d4e2dfa00fc15f2072007c3a980c101ee00240be8bef0bfa00fc0148030803f002c1d180b5003e1a9c64d8b20803f45ac225844702be0e8c05480b5015e0cc400f862300a60e0433d850f009d007e05a8283062203ba005cfc10012007c26a8ccb0182028c08980db0f5a3c2c32a80d90c3a38ac0b0826d042a002c05d817d20722fbc2fe8a5a817700247ef8b410c45002e78580d91c5600242f783750015028e051801f01761eb43a5801b045900de0bb862101fa00da05dc15f003e13540608ccb096600240be903901ee)) (q (ReplayFast.packedGroup 6 0xc0098017003200842bd806e8043000c00980170032026c03c84d7010e008434f86a70f0a1df408c837f167d008604d806e8033026c2be8d47071a2c9c0d581b1010e45ac048812d2001005e001807903e200645474013801e026c08180450e761e0402f8537001200fc28e8012800700fc03c800300160032009c00f00b20022001c0790b3e003c00480590176004c86c800f0012041c03c805f00c2142c01080bb000a0e440388031002e000c5884021a1b2026c03f81070602167c004846911ee44c403b8027047a00141c88766802f00c40198021002d009e29b84e50d1623dc89880770a3a12bc2fc87c30f05004e00980271ee1004e00980279992027a009cf69007a0252007c09b00f2026401f859f0026003c013804b008600ba025c0bb0b0e00144f2898503ca22fa017ced31db200bc7634027813601e46258043050a12843c281190a06012c5b78166801f017402f850721b213fc04c8013014201e42cf809b0db203e4059823d095e003c5f680771922050c3af401380f216c4036805f00d215f403c803f0b3e026c009925509421e14013802509d20f1454980730e5a01ec92f804d00ee08fc84a883c80e7026c80080bd091a45aa036c05f00d215f403c859f014201cc285806d018606540684073814215f403c80991526105420880b7047a003c03981ab010a1b02039d1d9200201cc1878352814301e42d84099801601e4006c00d082d025e04f8422812b33246c9408b8aa602a203bc0a7011501162a9804480e3052c04540658aa6072a027c5530f11012e19d808a806f154c19040198afe025425e400b806e002c84381cd001a21940f8804b003203b2025c05f0016012c04d908710ca22140358fe1045e03540a7874a8097002c10b86c0806f017c500800b90ca002c7f0801f00ed006664b83c12399002e04d81f100161a7400c819f006d006604581f100160c2c027801f071a44dc044800d10ca01ac025857d007e06440388c491f7e0cfc1a08b9f0282315c25d837f176200b4014862d003235bc04c8064809707c4005869d006d006602584250031013e0cd810d034644f2005c05f03e20e3400688650016018c2be8069009e0342005c09b0015023e2a780198b0e2b32005c00d03e2007c796800b1916386c076400b801a21940f8800b01d2315c64b400b80be01ac0f88865001a007c796805700160e3489b865b04e221240688875007e00646d4823701c100660068c57003e196c86e81c910ca09c40719067005a00a4212855301f6006400280cb13490066368854e80170e340058e1b00320a24074906a810b338c69f40778cb61b02035c01b00af007c360404f80da40dc70d40358aa645d200fc05f0116007c02a869b0a4e2ae404280f2803f007c01a801f0a16018c02b8731009e464c82f404f8116000419f83410e961ee402740578116007c34d809b00ae13fc283806b027a33bc05783392249015e00f8035887615a200fc0cf003e00d404d81ef015608ba01ac0cf003e000417a8443012e1d2a00fc1f70aa6033c03185370136007c01a82150142015c063886b014601dc04781068147026c06640a1806a033c031801f01a6000434d80a1043220bc15080d102561602050c09b019e018c08f81f1014238945a18e15024e093c7084035819e018c04d801f023e07c42f380350142028c0528e151c1e096c71240a58002026c435826f1f0a2322051c001043233b2050c09b000202fa01ac09b023e07c404b8bbd019a028a00fc0cf00c6028400f80970e9600043dc8219071a214401a809b23220b4a04bc08b067e31dc3c74035811600043ed87dd043220bc89285a102f20ce44a2862501fe025c052401f8116033c031809b071a44dc00080350f721f7410c882f0156007c6e280c8806b033c031809b071a44dc34d80ab06fe3714278803481571e5c60d80a481430e34000809b014203ac0d682af0dba14ec055904681a710fc06740cd90d603343c540cf811633242b480010d36026c6df80cf08220404013802509d20f1419c833b01a6142487d804d0e961f7489240d3811636fc06784110d36040419d84e9067204140008e0b224a07c43ee86f0819f18f4256862480e3003403840cd827600040e840cb98ba2542064d00102f102a60848c9480d31fe4398806918c63084054859a818f001492185b4818700b401f40c1816e05da015c627030e00ac45540bf8a5e012a03ec53d00f9005600a8008817716142c68008809b01340a140a7867603d200ec041026228b2005c01d0015006e00d800a814b094400540558ac6002a01bc38d01a100a6052800a802b00ac55f40118da2002600586c100362d34018800b0d82006c5a6802900122b6402a857b013601fc5368037002224d406d8015020d00a6005805500f2026c03f83590d82006c5a68029037a02ec01b8709020e09e4469889f02990156005809b00fe1b0400d8b4d00aa042405340bb8016006c5a68015802a2d6a014c029017e2c6a05ccf9300023e5a02cc07900b102d67fb800a814f154c02081c28147091c13180ce8007000c005407b89b6135a037c079019901b60d483ad005e115a016c07b013e01bc051802d00da34ba051cf5b0ae23a7a037c039005e01ba04fc09f007200bc6c1409f9b1a00b47b0407b80ca2adc01e807a8127086c19e405780ae) (q (ReplayFast.packedGroup 5 0x1e2c27084f7001e1dfa003c0030026014c00b80570002002c0038753099e42842f687bf002a0f2c04640078006005c02980890172086c04080410062001c027808b11e5001e00180530062004c00b800b01da0e0c003800c8027004c00c8a7b00020e6a00cc64500ad005e00b801f007e00640018029000a020402f85371f9e1dd47f1801b145629b48328a6680371b0c7bd8a3308aa2a1200cc00300a6007c04083d700b61b0c515401580be14dc00a8018802f014c00f8057002e12cc00d818716d1006e0018081008228ac5338653007e18740188aa0802f000c02980810082005c515805f0a6e299c01f8dbd198100660018a67010202e4484821d203200fa00bc053003e2da40018081008200fc001808100461dec36a917d16ad0056001808101721b0c488821d0069004e009806b00a5004e00480b9021202e402880b904361ea4007c711006d00360018081016206a46c280ed0039002607d8003802a01e405a80030012003405b80e5082100360048017001a331400a891700061a742bd80db024a0fc403c80b50136004c281801b20be02cc0569129225a403407a874a801b005c00a80b50012000c34e8079001e145482f83b90166003469183f5225a03d2006c0b50012005c007851500f2417c056900d0026150c00d8019001a31ec09981770076005c00980b5001a00ac2118039190d003e0078079016a3322007c03f004a01e405a85b100be141c00d8019002e0034010802d0c4a4764007402580f2463a010c079016a006402f85070b6200fc0099111095e00942d081770059006e00c8013002a017c05a80030d3a01e400d80010042009c017803f013a196c329859f00ce200c31a802d02020c4c0bb402f80f2005400c80b50026026c329863501f1009e2bd89048043006400b80130012000c010857b01b6331446f8cce804301d400c80130cb6194c02386648033005405a8079000600240728784802f005c03c80b50136004c87d8411016e10ca00bc05f016a01e404d8509002603e403c80b50136004c87d80ad24321e1403c80b50136004c02f90fb0a1616c43d180c2802b01e405a8755016a01e45cc400d80f2002c02f806300190026001869d00f219ec02f80630012002c085400980be13f4031809b002601bc009800900f2007c2cf805f00c613ac030867b00061a742d881010182030a009c2790005003e01d8015012e161c04780bb00922c5a004c00900be018c35c400980be018c3fc8501070e01e427e809b01f2017c03180c48007007c05a800f0006004c00b873b0f02017c29b8009007e01e428e87e0802f026c022807d02062bb404340138136) (ReplayFast.packedGroup 2 0x6b00061b14035805300d60004001c09b00050006004800500be015c00080550106024c04d80b8800b026c035800300ae000436280108007000c05c808100a6086c02b805f000214dc0038005008200c40328640800b000c0408029000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31880 : (runProg 6 (evenMask 217) (s31880,get4 s31880 0) p31880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h96 h99 h109 h112 h116 h117 h118 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4264 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z5576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z6220,Z1764,Z1764⟩,⟨(R u20 Z2673 20),(R Z7051 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z268,(R Z4971 u109 109),Z268,Z268⟩,⟨Z1070,(R (R Z5647 u96 96) u117 117),Z1070,Z1070⟩,⟨Z1963,(R Z6488 u116 116),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7287,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z5234,Z436,Z436⟩,⟨(R u57 Z1242 57),Z5777,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6731,Z2166,Z2166⟩,⟨Z3424,(R Z7564 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z653,(R Z5382 u109 109),Z653,Z653⟩,⟨Z1499,Z5972,Z1499,Z1499⟩,⟨(R (R Z2396 u109 109) u112 112),Z6859,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4440 u96 96) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R Z5595 u96 96),Z897,Z897⟩,⟨Z1831,Z6296,Z1831,Z1831⟩,⟨Z2827,Z7078,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z305 7),(R Z4995 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,(R (R Z5683 u109 109) u117 117),Z1113,Z1113⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6558,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z3199 126),(R Z7375 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z5278 u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5816,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2216,Z6753,Z2216,Z2216⟩,⟨Z3475,Z7606,Z3475,Z3475⟩⟩,⟨⟨Z692,Z5417,Z692,Z692⟩,⟨Z1594,Z6028,Z1594,Z1594⟩,⟨(R (R Z2449 u109 109) u112 112),Z6889,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4596 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5615 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1851 99),Z6360,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2875 u117 117),Z7133,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5029 u109 109) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5707,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6608,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7451 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z553 12),Z5310,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u91 Z1373 91),(R Z5836 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2247,(R Z6791 u116 116),Z2247,Z2247⟩,⟨Z3568,Z7736,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R Z5525 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6084,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),Z6922,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4927,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z986 20),(R (R Z5631 u96 96) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1897,Z6412,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7193,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5052 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z5749 u117 117),Z1184,Z1184⟩,⟨(R u57 Z2086 57),Z6698,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩,⟨⟨Z606,(R Z5350 u96 96),Z606,Z606⟩,⟨(R u20 Z1412 20),(R Z5852 u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2271,(R Z6816 u116 116),Z2271,Z2271⟩,⟨Z3663,Z7809,Z3663,Z3663⟩⟩,⟨⟨(R u12 Z770 12),(R Z5552 u112 112),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1744,Z6148,Z1744,Z1744⟩,⟨(R (R Z2607 u116 116) u118 118),Z6978,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4372 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5581 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1797 99),Z6236,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u20 Z2679 20),Z7058,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z286,Z4978,Z286,Z286⟩,⟨(R Z1075 u117 117),(R Z5651 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1973 u118 118),Z6500,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),Z7297,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5240 u96 96) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R (R Z5789 u109 109) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z6735,Z2175,Z2175⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5392 u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5988,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,(R Z6872 u116 116),Z2407,Z2407⟩,Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4464 u96 96),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R Z5599 u96 96),Z909,Z909⟩,⟨Z1835,Z6310,Z1835,Z1835⟩,⟨Z2839,Z7084,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R Z5008 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R Z5688 u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),Z6568,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7398,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5288 u109 109) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1326,(R (R Z5820 u109 109) u112 112),Z1326,Z1326⟩,⟨Z2222,(R Z6762 u116 116),Z2222,Z2222⟩,⟨Z3509,(R Z7630 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z700,(R Z5512 u96 96),Z700,Z700⟩,⟨(R Z1603 u96 96),Z6040,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2453 u109 109),Z6893,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4648 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z5619 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1859,Z6380,Z1859,Z1859⟩,⟨Z2885,Z7147,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z340 7),(R Z5036 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5718 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2056,Z6628,Z2056,Z2056⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7466 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5336 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1384 91),(R Z5840 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2251 12),Z6796,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3593,Z7760,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z733 71),(R Z5534 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6934,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4936,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z990 20),(R (R Z5635 u96 96) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6436,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7213 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z5198,Z387,Z387⟩,⟨(R u20 Z1199 20),(R Z5754 u112 112),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2117 121),(R Z6712 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7510 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z5356 u112 112),Z621,Z621⟩,⟨Z1461,(R Z5859 u117 117),Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u112 112),Z6829,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3675,(R Z7815 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5562 u109 109) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1752,Z6168,Z1752,Z1752⟩,⟨Z2613,(R Z6999 u116 116),Z2613,Z2613⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4396 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5587 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6252,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u20 Z2685 20),Z7069,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z290,(R (R Z4983 u96 96) u109 109),Z290,Z290⟩,⟨Z1082,Z5661,Z1082,Z1082⟩,⟨Z1977,Z6520,Z1977,Z1977⟩,⟨(R u64 Z3088 64),(R Z7305 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z476,(R Z5246 u96 96),Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z5796 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2185,Z6742,Z2185,Z2185⟩,⟨Z3443,Z7589,Z3443,Z3443⟩⟩,⟨⟨Z682,(R (R Z5399 u112 112) u117 117),Z682,Z682⟩,⟨Z1557,Z5998,Z1557,Z1557⟩,⟨Z2415,(R Z6879 u116 116),Z2415,Z2415⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4524 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R Z5606 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u35 35),Z6328,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2851,Z7096,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),Z5016,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z5692 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),Z6584,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3221 64),Z7412,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u91 Z538 91),(R Z5295 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1337,(R Z5827 u109 109),Z1337,Z1337⟩,⟨(R u99 Z2230 99),(R Z6777 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3524,(R Z7650 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z704,(R Z5516 u96 96),Z704,Z704⟩,⟨Z1623,Z6052,Z1623,Z1623⟩,⟨(R u64 Z2462 64),Z6898,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4669 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z978 20),(R Z5623 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1873,Z6388,Z1873,Z1873⟩,⟨Z2914,Z7163,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),(R Z5040 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5727 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z6666 u116 116),Z2069,Z2069⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7479,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5341 u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5844 u112 112),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u12 Z2255 12),(R Z6804 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3610,(R Z7766 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),Z5540,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z6114,Z1724,Z1724⟩,⟨Z2560,Z6942,Z2560,Z2560⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R (R Z5639 u96 96) u117 117),Z1038,Z1038⟩,⟨Z1931,Z6452,Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z7246 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5765 u109 109),Z1224,Z1224⟩,⟨(R Z2131 u109 109),Z6717,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3378,Z7527,Z3378,Z3378⟩⟩,⟨⟨Z628,Z5367,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5865 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,(R Z6837 u116 116),Z2310,Z2310⟩,⟨Z3692,(R Z7846 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5566 u112 112),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1756,Z6184,Z1756,Z1756⟩,⟨(R u99 Z2651 99),Z7038,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4424 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),(R (R Z5591 u96 96) u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6276,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7073,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R (R Z4987 u96 96) u117 117),Z295,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5673 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6536,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z7351 u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z486,Z5266,Z486,Z486⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5800 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,(R Z6746 u116 116),Z2189,Z2189⟩,⟨Z3456,Z7594,Z3456,Z3456⟩⟩,⟨⟨Z687,Z5406,Z687,Z687⟩,⟨(R Z1579 u27 27),Z6016,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2427,Z6885,Z2427,Z2427⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4564 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R (R Z5610 u96 96) u112 112),Z917,Z917⟩,⟨(R u99 Z1845 99),(R Z6344 u116 116),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2859,Z7113,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),Z5020,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5700,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R Z6594 u116 116),Z2042,Z2042⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7442 u116 116),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z549 12),Z5304,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u91 Z1368 91),(R Z5831 u109 109),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2243,Z6783,Z2243,Z2243⟩,⟨Z3550,Z7723,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z5520 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6064,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u64 Z2473 64),Z6911,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4732,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z982 20),(R (R Z5627 u96 96) u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1888,Z6400,Z1888,Z1888⟩,⟨(R (R Z2929 u116 116) u128 128),Z7179,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z5048,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5737 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u112 112),(R Z6682 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3321,(R Z7486 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5345 u96 96) u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u12 Z1406 12),(R (R Z5848 u112 112) u117 117),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2260 12),Z6812,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3653,(R Z7794 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),Z5548,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,Z6128,Z1738,Z1738⟩,⟨(R Z2584 u58 58),Z6960,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4951,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,(R (R Z5643 u96 96) u117 117),Z1049,Z1049⟩,⟨(R (R Z1950 u46 46) u54 54),Z6472,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7262,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5227 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R Z5771 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6723,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,Z7553,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u109 109),(R Z5378 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1495,Z5956,Z1495,Z1495⟩,⟨(R (R Z2320 u46 46) u61 61),Z6853,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z811,(R Z5570 u112 112),Z811,Z811⟩,⟨Z1760,Z6196,Z1760,Z1760⟩,⟨(R (R Z2661 u116 116) u123 123),Z7043,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R Z4228 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4272,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5577 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1793 99),Z6224,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u20 Z2675 20),Z7053,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z269,(R Z4972 u112 112),Z269,Z269⟩,⟨(R Z1072 u117 117),(R (R Z5648 u96 96) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1965,Z6492,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7289,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R Z5235 u96 96),Z440,Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5781,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2169,Z6732,Z2169,Z2169⟩,⟨Z3425,Z7568,Z3425,Z3425⟩⟩,⟨⟨Z654,(R Z5383 u112 112),Z654,Z654⟩,⟨(R u126 Z1533 126),Z5976,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4441 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5596 u96 96),Z899,Z899⟩,⟨Z1832,Z6300,Z1832,Z1832⟩,⟨Z2828,Z7079,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z316 7),Z5000,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5685 u109 109),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6560,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3205 126),(R Z7390 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,Z5283,Z491,Z491⟩,⟨Z1316,(R (R Z5817 u109 109) u112 112),Z1316,Z1316⟩,⟨(R u99 Z2217 99),Z6754,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3501,(R Z7621 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z693,(R Z5509 u96 96),Z693,Z693⟩,⟨Z1595,Z6030,Z1595,Z1595⟩,⟨(R (R Z2450 u109 109) u112 112),Z6890,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4624 u109 109) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z971 20),(R Z5616 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 Z1853 99),Z6362,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2877 u117 117),(R Z7135 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5032 u109 109) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5710 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2053,Z6610,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7459 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z554 12),Z5311,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u91 Z1375 91),(R Z5837 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2248,Z6793,Z2248,Z2248⟩,⟨Z3569,(R Z7739 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z722 7),(R Z5528 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6092,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2518 57),Z6924,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4929 u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z987 20),(R (R Z5632 u96 96) u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1919 u109 109),Z6416,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2945 57),Z7197,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z5053 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1193 20),Z5750,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),(R Z6704 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z5351 u96 96),Z609,Z609⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5854,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2276,Z6817,Z2276,Z2276⟩,⟨Z3666,(R Z7810 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u12 Z771 12),Z5557,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1746,Z6152,Z1746,Z1746⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6980 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4380,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5582 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1799 99),Z6240,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u20 Z2681 20),Z7060,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z287,(R Z4979 u96 96),Z287,Z287⟩,⟨Z1076,(R Z5652 u96 96),Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z6504,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3030 57),Z7298,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z459,(R Z5241 u96 96),Z459,Z459⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5792 u109 109) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2177,Z6737,Z2177,Z2177⟩,⟨Z3437,Z7585,Z3437,Z3437⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5394 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1545 126),Z5990,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2412,Z6874,Z2412,Z2412⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4465 u96 96),Z35,Z35⟩,⟨Z910,(R (R Z5601 u96 96) u112 112),Z910,Z910⟩,⟨Z1836,Z6312,Z1836,Z1836⟩,⟨Z2848,Z7089,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z5009,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R (R Z5689 u112 112) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),Z6570,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,Z7400,Z3211,Z3211⟩⟩,⟨⟨(R Z519 u27 27),(R Z5290 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1328,(R (R Z5821 u109 109) u112 112),Z1328,Z1328⟩,⟨(R u99 Z2224 99),Z6764,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3515,(R Z7632 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z701,(R (R Z5513 u96 96) u109 109),Z701,Z701⟩,⟨Z1614,Z6044,Z1614,Z1614⟩,⟨Z2459,Z6895,Z2459,Z2459⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4656 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z975 20),(R Z5620 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1862,Z6382,Z1862,Z1862⟩,⟨(R u64 Z2887 64),(R Z7150 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5037 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5723,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z6656,Z2059,Z2059⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7474,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z558 12),Z5337,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5841 u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u12 Z2252 12),Z6801,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3595,(R Z7761 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),(R Z5535 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6104,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6936,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R Z4939 u96 96),Z194,Z194⟩,⟨(R u20 Z996 20),(R (R Z5636 u96 96) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨(R u121 Z2950 121),Z7217,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5200 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1200 20),Z5759,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7512,Z3373,Z3373⟩⟩,⟨⟨Z623,Z5361,Z623,Z623⟩,⟨Z1464,Z5860,Z1464,Z1464⟩,⟨(R (R Z2291 u76 76) u112 112),Z6834,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3677,(R Z7835 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z782,(R Z5563 u109 109),Z782,Z782⟩,⟨Z1753,Z6172,Z1753,Z1753⟩,⟨Z2620,Z7012,Z2620,Z2620⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4408 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,(R Z5588 u96 96),Z859,Z859⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6256,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u20 Z2686 20),Z7070,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z292,(R (R Z4984 u96 96) u112 112),Z292,Z292⟩,⟨Z1088,Z5662,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3095 u58 58),Z7322,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z483,(R Z5251 u112 112),Z483,Z483⟩,⟨(R u121 Z1280 121),(R Z5797 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2186,Z6743,Z2186,Z2186⟩,⟨Z3446,Z7591,Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z5400 u112 112),Z683,Z683⟩,⟨(R Z1574 u27 27),Z6000,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2418,(R Z6881 u116 116),Z2418,Z2418⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4528 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z914 u84 84),(R Z5607 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u35 35),Z6332,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2856,Z7097,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),(R Z5017 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨Z2030,Z6586,Z2030,Z2030⟩,⟨Z3231,Z7413,Z3231,Z3231⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5296 u112 112),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1338,(R (R Z5828 u109 109) u117 117),Z1338,Z1338⟩,⟨(R u99 Z2233 99),Z6779,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3525,(R Z7683 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z705,(R (R Z5517 u96 96) u117 117),Z705,Z705⟩,⟨(R u64 Z1626 64),Z6056,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2463,(R Z6899 u116 116),Z2463,Z2463⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4671 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z979 20),(R Z5624 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1876,Z6392,Z1876,Z1876⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7168 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5041 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5731 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2072,(R Z6668 u116 116),Z2072,Z2072⟩,⟨Z3318,Z7480,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z562 12),(R Z5342 u96 96),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5845 u112 112),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2256,Z6806,Z2256,Z2256⟩,⟨Z3613,(R Z7768 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),Z5542,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,Z6116,Z1725,Z1725⟩,⟨Z2576,Z6953,Z2576,Z2576⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4948 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5640 u96 96),Z1044,Z1044⟩,⟨Z1937,Z6456,Z1937,Z1937⟩,⟨(R u121 Z2959 121),Z7253,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5222 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5768 u112 112),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2151,Z6718,Z2151,Z2151⟩,⟨Z3380,(R Z7529 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z631,Z5372,Z631,Z631⟩,⟨Z1475,Z5866,Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),Z6844,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3696,(R Z7849 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5567 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1757,Z6188,Z1757,Z1757⟩,⟨Z2652,Z7039,Z2652,Z2652⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4428 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z879 20),(R Z5592 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1818,Z6284,Z1818,Z1818⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,(R Z4988 u96 96),Z296,Z296⟩,⟨Z1103,Z5678,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6538,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7360 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z5269 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5801 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z6749,Z2196,Z2196⟩,⟨Z3458,(R Z7595 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z689,(R Z5413 u117 117),Z689,Z689⟩,⟨(R u91 Z1590 91),Z6020,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2444,Z6886,Z2444,Z2444⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4584,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),(R Z5611 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u99 Z1846 99),Z6348,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2860,(R Z7116 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5022 u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1139 7),(R Z5704 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2043,(R Z6596 u116 116),Z2043,Z2043⟩,⟨(R (R Z3260 u123 123) u128 128),Z7445,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5307 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u91 Z1369 91),(R (R Z5832 u109 109) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2244,Z6787,Z2244,Z2244⟩,⟨Z3563,Z7727,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z714 7),Z5522,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2476 u46 46),Z6912,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3824⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4921,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z983 20),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1893,Z6404,Z1893,Z1893⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7185,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z5049,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u112 112),(R Z6684 u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3322,Z7490,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z566 12),(R Z5346 u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z5849 u112 112) u117 117),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u12 Z2261 12),Z6813,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3654,Z7803,Z3654,Z3654⟩⟩,⟨⟨(R u71 Z751 71),Z5549,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z6130,Z1740,Z1740⟩,⟨(R (R Z2585 u54 54) u58 58),Z6961,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4966 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,(R Z5644 u96 96),Z1050,Z1050⟩,⟨Z1951,Z6476,Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z7266,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5228 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5772 u112 112),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6725,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3386,Z7554,Z3386,Z3386⟩⟩,⟨⟨(R Z650 u109 109),Z5379,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1496,Z5960,Z1496,Z1496⟩,⟨(R u126 Z2391 126),(R Z6854 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5571 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6200,Z1761,Z1761⟩,⟨Z2668,Z7044,Z2668,Z2668⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4276,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5578,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1794 99),(R Z6228 u116 116),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u20 Z2676 20),Z7054,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z270,(R Z4975 u117 117),Z270,Z270⟩,⟨(R Z1073 u117 117),(R (R Z5649 u96 96) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1968,Z6494,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7293,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5236 u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),(R Z5784 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z6733,Z2171,Z2171⟩,⟨Z3427,(R Z7576 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z657,Z5389,Z657,Z657⟩,⟨(R u126 Z1535 126),Z5980,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,(R Z6861 u116 116),Z2402,Z2402⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4443 u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5597 u96 96),Z907,Z907⟩,⟨Z1833,Z6304,Z1833,Z1833⟩,⟨Z2833,(R Z7080 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z317 7),Z5001,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5686 u109 109),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R Z6562 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3206 126),Z7392,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5285 u109 109) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1322,(R (R Z5818 u109 109) u112 112),Z1322,Z1322⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨Z3503,(R Z7625 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z696,(R Z5510 u96 96),Z696,Z696⟩,⟨(R u91 Z1597 91),Z6032,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6891,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4636 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z972 20),(R (R Z5617 u96 96) u109 109),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1855,Z6368,Z1855,Z1855⟩,⟨Z2878,(R Z7143 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R Z5033 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5711,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2054,Z6620,Z2054,Z2054⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7462,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5327 u96 96),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u91 Z1379 91),(R Z5838 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u12 Z2249 12),Z6794,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3570,(R Z7746 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),Z5530,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6094 u116 116),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2535 121),Z6928,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4933 u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z988 20),(R (R Z5633 u96 96) u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1920 u117 117),Z6428,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),Z7198,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z5056,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u20 Z1194 20),Z5751,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2095 57),Z6708,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7499 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z615,Z5354,Z615,Z615⟩,⟨(R u91 Z1424 91),Z5855,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2282,Z6818,Z2282,Z2282⟩,⟨Z3672,Z7812,Z3672,Z3672⟩⟩,⟨⟨Z774,Z5558,Z774,Z774⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R Z2611 u118 118),Z6988,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5583 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1805 99),Z6244,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u20 Z2682 20),Z7064,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z288,(R Z4981 u96 96),Z288,Z288⟩,⟨Z1077,(R Z5656 u112 112),Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z6512,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3032 57),Z7299,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,(R (R Z5243 u96 96) u117 117),Z472,Z472⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5794 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2180,Z6738,Z2180,Z2180⟩,⟨Z3439,(R Z7586 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z679,(R Z5397 u112 112),Z679,Z679⟩,⟨(R u126 Z1546 126),Z5992,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2413,Z6875,Z2413,Z2413⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4485 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z911 u84 84),(R Z5602 u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨Z2849,Z7090,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),Z5011,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R Z5690 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6572,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z3219 64),Z7401,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u91 Z531 91),(R Z5292 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1331,(R (R Z5822 u109 109) u112 112),Z1331,Z1331⟩,⟨(R u99 Z2226 99),Z6771,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3519,Z7639,Z3519,Z3519⟩⟩,⟨⟨Z702,(R (R Z5514 u96 96) u112 112),Z702,Z702⟩,⟨(R u64 Z1615 64),Z6046,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 Z2460 64),Z6896,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4665 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z976 20),(R (R Z5621 u96 96) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1870 u116 116),Z6384,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2888,Z7158,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5038 u112 112) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z5724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2062,Z6660,Z2062,Z2062⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7475,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z559 12),Z5339,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5842 u112 112),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2253,Z6802,Z2253,Z2253⟩,⟨Z3596,Z7762,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),(R Z5538 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,Z6108,Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z6938,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4940,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z5637 u96 96) u112 112),Z1023,Z1023⟩,⟨Z1925,(R Z6444 u116 116),Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7223,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5201 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,(R (R Z5761 u109 109) u112 112),Z1206,Z1206⟩,⟨(R u121 Z2123 121),Z6715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z7518,Z3375,Z3375⟩⟩,⟨⟨Z625,(R Z5365 u109 109),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),Z5862,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6835,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3689,(R Z7844 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5564 u109 109),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1754,Z6176,Z1754,Z1754⟩,⟨(R Z2634 u35 35),Z7031,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5589 u96 96),Z864,Z864⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6260,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2735,Z7071,Z2735,Z2735⟩⟩,⟨⟨Z293,(R Z4985 u96 96),Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5665 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z6528 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7330 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z484,(R Z5260 u109 109),Z484,Z484⟩,⟨Z1288,(R (R Z5798 u112 112) u117 117),Z1288,Z1288⟩,⟨Z2187,Z6744,Z2187,Z2187⟩,⟨Z3447,Z7592,Z3447,Z3447⟩⟩,⟨⟨Z684,(R Z5401 u112 112),Z684,Z684⟩,⟨Z1577,Z6008,Z1577,Z1577⟩,⟨Z2423,(R Z6883 u116 116),Z2423,Z2423⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,(R Z5608 u96 96),Z915,Z915⟩,⟨(R Z1843 u35 35),Z6336,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2857,(R Z7105 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z330 71),Z5018,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5695,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,Z6588,Z2031,Z2031⟩,⟨Z3257,(R Z7421 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z547 12),(R Z5297 u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1339,(R Z5829 u109 109),Z1339,Z1339⟩,⟨(R Z2238 u123 123),Z6780,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3531,(R Z7695 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),(R Z5518 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,⟨(R u64 Z2464 64),Z6900,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4672 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1879,(R Z6394 u116 116),Z1879,Z1879⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7172 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z5045,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5732 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2075,Z6672,Z2075,Z2075⟩,⟨Z3319,(R Z7481 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z563 12),(R Z5343 u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1394,(R Z5846 u112 112),Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z6807,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3620,Z7791,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z5543 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z6120,Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6955,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4949,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5641 u96 96),Z1046,Z1046⟩,⟨(R (R Z1945 u46 46) u54 54),Z6460,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z7255 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5223,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5769 u112 112),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6719,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3382,(R Z7544 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z5375 u112 112),Z646,Z646⟩,⟨Z1484,(R Z5871 u117 117),Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6846 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3707,Z7850,Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5568 u112 112) u117 117),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1758,Z6192,Z1758,Z1758⟩,⟨(R u99 Z2655 99),Z7041,(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4432 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,(R Z5593 u96 96),Z882,Z882⟩,⟨Z1829,(R Z6288 u116 116),Z1829,Z1829⟩,⟨Z2825,Z7076,Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z4989 u96 96),Z297,Z297⟩,⟨Z1105,(R (R Z5680 u109 109) u112 112),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z6550,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7367,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5270 u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1312 u58 58),Z5805,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2210 u35 35),Z6750,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3469,Z7596,Z3469,Z3469⟩⟩,⟨⟨Z690,(R Z5414 u117 117),Z690,Z690⟩,⟨(R u91 Z1591 91),(R Z6022 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2446,Z6887,Z2446,Z2446⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4592 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z958 91),(R Z5612 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u99 Z1848 99),Z6352,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2868,Z7118,Z2868,Z2868⟩⟩,⟨⟨Z334,Z5027,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5705,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,Z6600,Z2044,Z2044⟩,⟨(R Z3261 u128 128),Z7448,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5308 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1370 91),(R (R Z5833 u109 109) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2245,Z6788,Z2245,Z2245⟩,⟨Z3564,(R Z7728 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z716 7),Z5523,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6918,Z2507,Z2507⟩,Z3825⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4924 u96 96),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z984 20),(R (R Z5629 u96 96) u109 109),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1894,Z6408,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z7191,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z5050,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5745,Z1177,Z1177⟩,⟨(R Z2082 u112 112),Z6688,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3324,Z7491,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z572 12),(R (R Z5348 u96 96) u117 117),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u20 Z1409 20),(R Z5850 u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u12 Z2262 12),Z6814,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3658,(R Z7806 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z754,Z5550,Z754,Z754⟩,⟨Z1741,Z6132,Z1741,Z1741⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6969 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4060⟩⟩,⟨⟨⟨Z247,Z4967,Z247,Z247⟩,⟨Z1051,(R Z5645 u96 96),Z1051,Z1051⟩,⟨Z1954,Z6480,Z1954,Z1954⟩,⟨(R (R u121 Z2964 121) u123 123),Z7267,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5231 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5773 u112 112),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2163,Z6726,Z2163,Z2163⟩,⟨Z3388,(R Z7559 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u109 109),Z5380,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1497,Z5964,Z1497,Z1497⟩,⟨(R u126 Z2393 126),Z6857,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3713⟩,⟨⟨(R u1 Z817 1),(R Z5573 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z6212,Z1762,Z1762⟩,⟨Z2669,Z7048,Z2669,Z2669⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4288 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5579,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1796 99),Z6232,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2678,Z7056,Z2678,Z2678⟩⟩,⟨⟨Z271,Z4976,Z271,Z271⟩,⟨(R Z1074 u117 117),(R Z5650 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1971 u118 118),Z6496,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),Z7295,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5239 u96 96) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),Z5786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6734,Z2173,Z2173⟩,⟨Z3430,Z7578,Z3430,Z3430⟩⟩,⟨⟨Z663,(R (R Z5390 u109 109) u112 112),Z663,Z663⟩,⟨(R u126 Z1536 126),Z5984,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2404,Z6869,Z2404,Z2404⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4444 u96 96) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5598 u96 96),Z908,Z908⟩,⟨Z1834,Z6308,Z1834,Z1834⟩,⟨Z2836,Z7082,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z318 71),(R Z5005 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,(R Z5687 u112 112),Z1119,Z1119⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6564 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 Z3209 126),(R Z7393 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R Z5287 u109 109),Z493,Z493⟩,⟨Z1325,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1325,Z1325⟩,⟨(R u99 Z2220 99),Z6760,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3505,(R Z7628 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z699,(R Z5511 u96 96),Z699,Z699⟩,⟨(R u91 Z1598 91),Z6036,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2452 u112 112),Z6892,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4644 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R (R Z5618 u96 96) u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1857,Z6370,Z1857,Z1857⟩,⟨Z2884,Z7146,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z339 7),(R Z5035 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5715,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z6622 u116 116),Z2055,Z2055⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7465,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5333 u112 112),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u91 Z1381 91),(R (R Z5839 u112 112) u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2250,Z6795,Z2250,Z2250⟩,⟨Z3589,(R Z7757 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),Z5531,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z6096 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6932,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4935,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z989 20),(R (R (R Z5634 u96 96) u112 112) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6432,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),(R Z7200 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z5195 u96 96),Z386,Z386⟩,⟨(R u20 Z1195 20),Z5752,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2112 121),(R Z6710 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,Z7508,Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z5355 u109 109),Z620,Z620⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5858 u117 117),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2289 u112 112),(R Z6827 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3674,(R Z7813 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5559 u109 109) u112 112),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1750,Z6160,Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6990 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z5585,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1808 99),Z6248,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u20 Z2684 20),Z7068,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z289,(R Z4982 u96 96),Z289,Z289⟩,⟨Z1079,Z5657,Z1079,Z1079⟩,⟨(R Z1976 u118 118),Z6516,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3071,Z7303,Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z5245 u96 96),Z473,Z473⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5795 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2183,Z6739,Z2183,Z2183⟩,⟨Z3441,Z7588,Z3441,Z3441⟩⟩,⟨⟨Z680,(R Z5398 u112 112),Z680,Z680⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨Z2414,(R Z6876 u116 116),Z2414,Z2414⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4488 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z912 u84 84),(R Z5603 u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1838,Z6320,Z1838,Z1838⟩,⟨Z2850,(R Z7093 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),(R Z5014 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R Z5691 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6580,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z3220 64),(R Z7409 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z5294 u112 112) u117 117),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1336,(R Z5826 u109 109),Z1336,Z1336⟩,⟨Z2228,Z6774,Z2228,Z2228⟩,⟨Z3521,(R Z7641 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z703,(R Z5515 u96 96),Z703,Z703⟩,⟨(R u64 Z1616 64),Z6048,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2461,Z6897,Z2461,Z2461⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z977 20),(R Z5622 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,Z6386,Z1871,Z1871⟩,⟨Z2897,(R Z7161 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z343 7),(R Z5039 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R Z5725 u109 109) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2068,Z6664,Z2068,Z2068⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7477 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z560 12),(R Z5340 u96 96),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5843 u112 112) u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2254,Z6803,Z2254,Z2254⟩,⟨Z3608,(R Z7764 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z740 71),Z5539,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z6112,Z1723,Z1723⟩,⟨(R Z2556 u117 117),Z6940,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4945 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R Z5638 u96 96),Z1032,Z1032⟩,⟨Z1928,Z6448,Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z7225 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5205,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5764 u109 109) u117 117),Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z6716,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,(R Z7520 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z626,(R Z5366 u112 112),Z626,Z626⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5864 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6836,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3690,Z7845,Z3690,Z3690⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5565 u109 109),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1755,Z6180,Z1755,Z1755⟩,⟨(R Z2637 u35 35),Z7037,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z875 20),(R (R Z5590 u96 96) u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6272,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7072,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4986 u96 96),Z294,Z294⟩,⟨(R (R Z1101 u30 30) u54 54),Z5670,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6532,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7341 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z485,(R Z5261 u112 112),Z485,Z485⟩,⟨Z1302,(R Z5799 u112 112),Z1302,Z1302⟩,⟨Z2188,Z6745,Z2188,Z2188⟩,⟨Z3454,Z7593,Z3454,Z3454⟩⟩,⟨⟨Z685,(R Z5402 u112 112),Z685,Z685⟩,⟨(R Z1578 u27 27),Z6012,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2425,Z6884,Z2425,Z2425⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z916 u84 84),(R (R Z5609 u96 96) u109 109),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1844,Z6340,Z1844,Z1844⟩,⟨Z2858,Z7108,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),Z5019,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5696,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,⟨(R (R Z3258 u123 123) u128 128),Z7430,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z5301,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1340,(R Z5830 u109 109),Z1340,Z1340⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨Z3534,Z7708,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R Z5519 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z6062,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6909,Z2472,Z2472⟩,Z3809⟩⟩,⟨⟨⟨Z141,(R Z4716 u117 117),Z141,Z141⟩,⟨(R u20 Z981 20),(R (R Z5626 u96 96) u109 109),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1885,(R Z6396 u116 116),Z1885,Z1885⟩,⟨(R (R Z2928 u118 118) u128 128),Z7173,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z5046,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5736 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u112 112),Z6680,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3320,(R Z7484 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5344 u96 96) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u20 Z1405 20),(R (R Z5847 u112 112) u117 117),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u12 Z2258 12),Z6808,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3635,(R Z7792 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R Z5544 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z6124,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6957 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,(R Z5642 u96 96),Z1047,Z1047⟩,⟨(R (R Z1949 u46 46) u54 54),Z6464,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7261,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5224,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u84 84),(R (R Z5770 u112 112) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6720,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3384,Z7552,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u109 109),Z5377,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1487,Z5872,Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),Z6847,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3708,(R Z7851 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5569 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1759,Z6194,Z1759,Z1759⟩,⟨(R u99 Z2658 99),Z7042,(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4436 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R (R Z5594 u96 96) u117 117),Z895,Z895⟩,⟨Z1830,Z6292,Z1830,Z1830⟩,⟨Z2826,Z7077,Z2826,Z2826⟩⟩,⟨⟨Z298,(R Z4990 u96 96),Z298,Z298⟩,⟨Z1108,(R Z5682 u109 109),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6554,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3198 126),Z7372,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z489 u76 76),Z5275,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5813 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2213 u35 35),Z6751,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3472,Z7602,Z3472,Z3472⟩⟩,⟨⟨Z691,Z5415,Z691,Z691⟩,⟨(R u91 Z1592 91),(R Z6024 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6888,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4593 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z961 91),(R Z5614 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u99 Z1849 99),Z6356,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2874 u117 117),(R Z7126 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z5028,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5706,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z6606,Z2047,Z2047⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7449,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z552 12),(R Z5309 u117 117),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u91 Z1372 91),(R (R Z5834 u109 109) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u12 Z2246 12),Z6789,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3566,Z7729,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z719 7),(R Z5524 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩⟩,⟨⟨⟨Z180,Z4926,Z180,Z180⟩,⟨(R u20 Z985 20),(R (R Z5630 u96 96) u109 109),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1895,Z6410,Z1895,Z1895⟩,⟨(R u57 Z2940 57),Z7192,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5051 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5748 u117 117),Z1182,Z1182⟩,⟨Z2083,Z6692,Z2083,Z2083⟩,⟨Z3325,Z7496,Z3325,Z3325⟩⟩,⟨⟨Z599,(R Z5349 u96 96),Z599,Z599⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5851 u112 112),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2270,Z6815,Z2270,Z2270⟩,⟨Z3661,Z7808,Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z5551 u109 109),Z758,Z758⟩,⟨Z1743,Z6136,Z1743,Z1743⟩,⟨Z2596,Z6976,Z2596,Z2596⟩,Z4068⟩⟩,⟨⟨⟨Z267,Z4968,Z267,Z267⟩,⟨Z1054,(R Z5646 u96 96),Z1054,Z1054⟩,⟨Z1957,Z6484,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7278,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5233,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5775 u117 117),Z1235,Z1235⟩,⟨Z2164,(R Z6729 u116 116),Z2164,Z2164⟩,⟨Z3390,(R Z7562 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z652,Z5381,Z652,Z652⟩,⟨Z1498,Z5968,Z1498,Z1498⟩,⟨(R u126 Z2394 126),Z6858,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3715⟩,⟨⟨(R u1 Z823 1),Z5575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6216,Z1763,Z1763⟩,⟨(R u20 Z2670 20),Z7049,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z4260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31880 ok31880)
