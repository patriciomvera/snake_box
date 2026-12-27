import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s30416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682626059) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 819749693805658152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 9371927891819419615318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 109960827576454) (lf 126453166243942) (lf 109960827576454) (lf 109960827576454)) (node (lf 1450033) (lf 8486367059599694495788) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1130496974353940492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 7453205263087864905748) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 128654940913716) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 9150566945342316298294) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332690034775) (lf 1130504672680280102) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 108861986488346) (lf 3440955) (lf 3440955))) (node (node (lf 990878240020267148) (lf 139652204838996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7231817306008113594376) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 1053941278180196404) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 1053942375476805672) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062962225558880396) (lf 9371981937213971415130) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372063017957162926262) (lf 6125039685380314759180) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 1035922479812231212) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 16845537300) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 101165002326036) (lf 3195163) (lf 3195163))) (node (node (lf 954848892909928580) (lf 139650191573046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9150449853951027707962) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 108862389141536) (lf 3260747) (lf 3260747))) (node (node (lf 53330676293661) (lf 15033303136) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 8486466154184659615816) (lf 14295867589) (lf 14295867589)) (node (lf 1941709) (lf 7969732104954111623176) (lf 1941709) (lf 1941709)) (node (lf 12482723851) (lf 118758665027626) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 4630683653) (lf 1116998270033264704) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 109958679560232) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 1053968764158951526) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 6789167508031340363788) (lf 8523735135) (lf 8523735135))) (node (node (lf 1187975) (lf 13690830888) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869908) (lf 9150503893848021368884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043081) (lf 1130493676758532122) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309863) (lf 7231952421693516349462) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (node (lf 12953542839) (lf 9371909862027747311674) (lf 12953542839) (lf 12953542839)) (node (lf 15235326117) (lf 138002266046538) (lf 15235326117) (lf 15235326117)) (node (lf 3490139) (lf 7969759141945038684196) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 85769423487004) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1053952271484534856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 7969759126551875895304) (lf 140203773485263) (lf 140203773485263)) (node (lf 15033491552) (lf 107764488110136) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 581639) (lf 1008923973335646294) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1117012562409111592) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1130496974085505032) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227907) (lf 82473304375316) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 116559775957036) (lf 9731940489) (lf 9731940489)) (node (lf 11437512781245968695318) (lf 864791191529979958) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1126020867820241098) (lf 1130512368859136032) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375413) (lf 7453205266386399789082) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 136352864600136) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526449) (lf 1144016568390123578) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 6051198663690790535176) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 6494019617145101828134) (lf 3408241) (lf 3408241))) (node (node (lf 88253503491431971867082756) (lf 954848890426392604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270217) (lf 9150566961834990714964) (lf 14564270217) (lf 14564270217)) (node (lf 1666396739890462770) (lf 108860778528776) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 810733704162213916) (lf 972885277960503364) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286727) (lf 9329049640) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 954857684640038952) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 1035945569556414550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 352267) (lf 128652189499498) (lf 352267) (lf 352267)) (node (lf 62125695672361) (lf 7896107278036934131756) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1130514566540247052) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 8634112154473037873206) (lf 66524816023607) (lf 66524816023607)) (node (lf 69825364451415) (lf 137999850127398) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 1071941381092261914) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692805) (lf 9150620994035402981440) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407546245291) (lf 6125039683181291503624) (lf 131407546245291) (lf 131407546245291)) (node (lf 9060024331) (lf 8781541983078813581350) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1335443) (lf 1116991672963498036) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145828) (lf 1035930175722176552) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 1117012562409291866) (lf 1695823) (lf 1695823)) (node (lf 16712130745) (lf 7305631306099873546252) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552966797) (lf 119857237147676) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550840499) (lf 1116987273641852972) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1130493676490096662) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 111060607123476) (lf 3490077) (lf 3490077))) (node (node (lf 954862087519248516) (lf 116560715481146) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136351858475188) (lf 900822187572265018) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925347) (lf 1130534360165761072) (lf 1925347) (lf 1925347)) (node (lf 3490125) (lf 972865486751203360) (lf 3490125) (lf 3490125))) (node (node (lf 106113677910173) (lf 15435956326) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 9371909869724328706120) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 6494001586253917896712) (lf 62129856929895) (lf 62129856929895)) (node (lf 12886040640) (lf 101166881374256) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13221568645) (lf 1008916276754251848) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 963886874261880872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698586323) (lf 9372063008604333998182) (lf 14698586323) (lf 14698586323)) (node (lf 1040497) (lf 6789194529629104635916) (lf 1040497) (lf 1040497))) (node (node (lf 1695883) (lf 15033172008) (lf 1695883) (lf 1695883)) (node (lf 101716973740181) (lf 8265123228703135580212) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930377) (lf 1130504671874973722) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 8781478923887937257494) (lf 3244331) (lf 3244331))) (node (node (lf 50031738707987) (lf 128655746220096) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114341559) (lf 9371927876426256826426) (lf 17114341559) (lf 17114341559)) (node (lf 15906414757) (lf 138004682096734) (lf 15906414757) (lf 15906414757)) (node (lf 3514795) (lf 7969786163542802956324) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 8633850931400998748188) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 954875278705459276) (lf 1646665) (lf 1646665)) (node (lf 131407344877774) (lf 7453277314084833198088) (lf 131407344877774) (lf 131407344877774)) (node (lf 15436177510) (lf 7969885253729721565240) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 1630343) (lf 1117010363385823243) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1053968763756265512) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 6789095454835348815892) (lf 3293443) (lf 3293443))) (node (node (lf 11879456905) (lf 128654404042796) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 900819988549009462) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 1130534359092019232) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3506485) (lf 7231862351899992031258) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635340) (lf 126457528238156) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115221553312) (lf 7896107289032050409536) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526599) (lf 7969660047360073564168) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424627) (lf 7305703377987562766374) (lf 3424627) (lf 3424627))) (node (node (lf 12148056227) (lf 9150593952646429409308) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 1035944470044786772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7969903241739952013320) (lf 2023603) (lf 2023603)) (node (lf 1008892087766876188) (lf 130855172161606) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814492802809900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 1053936877918584872) (lf 126456052375686) (lf 126456052375686)) (node (lf 182524098199564) (lf 1144031961552912470) (lf 182524098199564) (lf 182524098199564)) (node (lf 16712130775) (lf 6272586616372495335436) (lf 16712130775) (lf 16712130775))) (node (node (lf 1400971) (lf 136348770959472) (lf 1400971) (lf 1400971)) (node (lf 91882494582086001678942224) (lf 954857686519414828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 1130485979774369812) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 6494001592850987663380) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626131) (lf 116560447045686) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119913) (lf 9150639002936354357302) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690018337) (lf 1130511270018580522) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7969732118148251156512) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 123159932829786) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1116998268758130752) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224444023324234498250) (lf 87970057289736) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 10470121500) (lf 6789194546121779052586) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1089541) (lf 900822189384204346) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1144016568389681192) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 6125057699778824273932) (lf 2056427) (lf 2056427))) (node (node (lf 7527046286980976582794) (lf 10469900316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 819754095744565300) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1130504671606538262) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 6493947550754970746902) (lf 3244321) (lf 3244321))) (node (node (lf 10256777044239291965446) (lf 126456320278586) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 172627285393450) (lf 9150503897146556252218) (lf 172627285393450) (lf 172627285393450)) (node (lf 15504007363) (lf 1130522266074546232) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7305658340891777351716) (lf 3473749) (lf 3473749))) (node (node (lf 123705863938193) (lf 136355146301546) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 8486511190180933402696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 7453232278088559411208) (lf 69826572574823) (lf 69826572574823)) (node (lf 14228185172) (lf 107763951239216) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 11074183301) (lf 112157702848523) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1117009263874179112) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1144050653250650224) (lf 14430134467) (lf 14430134467)) (node (lf 991329) (lf 101164465455116) (lf 991329) (lf 991329))) (node (node (lf 927828394321723526) (lf 16643981352) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101167217918100) (lf 1035926877858742324) (lf 101167217918100) (lf 101167217918100)) (node (lf 1117015867454570696) (lf 16845586458) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3457325) (lf 891795195900248086) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603027) (lf 112163608428616) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114259615) (lf 8634112156672061128762) (lf 17114259615) (lf 17114259615)) (node (lf 13208400242012121219142) (lf 6051162634893771505672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539303) (lf 828752497698340900) (lf 3539303) (lf 3539303))) (node (node (lf 11476983971) (lf 819740901605031964) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 9150621000632472748108) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584210993) (lf 8781442887394336833544) (lf 7584210993) (lf 7584210993)) (node (lf 1106032) (lf 12348801080) (lf 1106032) (lf 1106032)))) (node (node (node (lf 9740205138888510980100) (lf 1117012563684425818) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 128650377510952) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 137997836861448) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 84672327663636) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 100067638165556) (lf 1543675923) (lf 1543675923)) (node (lf 16577405111) (lf 954863184077553718) (lf 16577405111) (lf 16577405111)) (node (lf 14832853149) (lf 1130504672546062372) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 747682206847385626) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 139651667968076) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 8486457142587358347328) (lf 13624713411) (lf 13624713411)) (node (lf 1892553) (lf 6051207670890045292552) (lf 1892553) (lf 1892553)) (node (lf 3375481) (lf 8781442903887011250214) (lf 3375481) (lf 3375481))) (node (node (lf 12148056197) (lf 9371981903129110954012) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 9371999948313946046548) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 972852292611670024) (lf 1859795) (lf 1859795)) (node (lf 85769423388683) (lf 14496284760) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1008905279020367912) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 9371954915616207143002) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783927) (lf 7453178237092054122508) (lf 17114783927) (lf 17114783927))) (node (node (lf 80999653353768227677749252) (lf 1144050654123114616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352044) (lf 981879284283686956) (lf 12886352044) (lf 12886352044)) (node (lf 1108004270019068054) (lf 1130494775867523092) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 93468420816916) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670533) (lf 126456051843126) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511308769138242404392) (lf 7822284280641524072506) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101296800) (lf 138000118562858) (lf 15101296800) (lf 15101296800)) (node (lf 3342663) (lf 7231952427191074488352) (lf 3342663) (lf 3342663))) (node (node (lf 10671579287) (lf 136354072559706) (lf 10671579287) (lf 10671579287)) (node (lf 13758963909) (lf 8265096218100487585864) (lf 13758963909) (lf 13758963909)) (node (lf 9224444022773874507946) (lf 6789140484234552836104) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 11543863340) (lf 101166478721066) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 4630585349) (lf 1116994971498381370) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1116998268757737512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 9371999954911015813216) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413))) (node (node (lf 253959) (lf 12080021544) (lf 253959) (lf 253959)) (node (lf 6863008549520194945170) (lf 7896107282434980642868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441764553) (lf 16845553686) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260709) (lf 6493992586751244533782) (lf 3260709) (lf 3260709))) (node (node (lf 819742003734659206) (lf 139650460008506) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824107) (lf 954865383100809274) (lf 12550824107) (lf 12550824107)) (node (lf 1941731) (lf 16845946950) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 747687704405524516) (lf 3359067) (lf 3359067))) (node (node (lf 1008894837821505680) (lf 139654620758136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023060679) (lf 9371954905720602493000) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324303) (lf 8781397851398063046664) (lf 69826438324303) (lf 69826438324303)) (node (lf 14362001419) (lf 111062486171696) (lf 14362001419) (lf 14362001419)))) (node (node (node (lf 1105927) (lf 1035944469373550603) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458380) (lf 1144031961552699432) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043744303020015894674) (lf 1130488177992351752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 794689) (lf 108861046964236) (lf 794689) (lf 794689))) (node (node (lf 3288473613) (lf 102266124582956) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7822257256844736544822) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1130494776672829472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 6125039693076896153626) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539944263818) (lf 123158724870216) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139650863120542) (lf 1053944574903140410) (lf 139650863120542) (lf 139650863120542)) (node (lf 15504007367) (lf 76974940848136) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 11006623780) (lf 3457387) (lf 3457387))) (node (node (lf 15235113123) (lf 7379562406379015110684) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 8265105231896812109908) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 101164197019656) (lf 974899) (lf 974899)) (node (lf 16643981323) (lf 1071957873766678584) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 79174032212100) (lf 123154631360608) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 139646433361960) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 1130488178260787212) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 116560312827956) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 9150548930943806783542) (lf 12282290327) (lf 12282290327)) (node (lf 14832804045) (lf 137999715909668) (lf 14832804045) (lf 14832804045)) (node (lf 3227961) (lf 792718203121172506) (lf 3227961) (lf 3227961))) (node (node (lf 121506572181645) (lf 126458065109076) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 963875880890449984) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227)) (node (lf 3473785) (lf 101166210285606) (lf 3473785) (lf 3473785))) (node (node (lf 30239724216359) (lf 1116978477548830748) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 8486484176279750525014) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543)) (lf 94567328481320))))) (node (node (node (node (node (lf 155653) (lf 126453166161960) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 864785690750451752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 1008923971792142422) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800663) (lf 7969660049559096819724) (lf 8523800663) (lf 8523800663))) (node (node (lf 1138699) (lf 1117019159478976523) (lf 1138699) (lf 1138699)) (node (lf 35737416622121) (lf 864785693971841068) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 87970862596116) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 12080513076) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 1008906379606097974) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701915) (lf 1130512369261789222) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 891797394923503642) (lf 3473723) (lf 3473723))) (node (node (lf 990879889489035404) (lf 119861129461846) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 9371954901322555981888) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 84671522357256) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 7969876236634862157862) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 98963563118603) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 100063074762792) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 1053962167089184858) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 9150620983040286703660) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 137998642167828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 7969822183543728963604) (lf 3244315) (lf 3244315))) (node (node (lf 954862087519248530) (lf 105565599039546) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184565) (lf 9371810782835944980538) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913024067) (lf 1130514568956166192) (lf 6913024067) (lf 6913024067)) (node (lf 3375437) (lf 118757993938976) (lf 3375437) (lf 3375437))) (node (node (lf 10625612834976808796176) (lf 136354475212896) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758931077) (lf 8634040106774604464200) (lf 13758931077) (lf 13758931077)) (node (lf 1941677) (lf 738665111987978248) (lf 1941677) (lf 1941677)) (node (lf 12483387450) (lf 130853293113386) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 9463472261) (lf 918844284475113544) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 1053954470104891432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 9150639029324633423974) (lf 6107603027) (lf 6107603027)) (node (lf 17114783983) (lf 7453250294686092181516) (lf 17114783983) (lf 17114783983))) (node (node (lf 1302673) (lf 14227767336) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 8265096207105371308084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622493385) (lf 1130494776270176282) (lf 123709622493385) (lf 123709622493385)) (node (lf 3457321) (lf 7305739397988488773654) (lf 3457321) (lf 3457321))) (node (node (lf 32437539397651) (lf 119859653066816) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953542815) (lf 8265123232001670463546) (lf 12953542815) (lf 12953542815)) (node (lf 1941701) (lf 1130534361910591562) (lf 1941701) (lf 1941701)) (node (lf 3539291) (lf 6789194542823244169252) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 1116978477548240924) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 9150639012831959007304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452495) (lf 6789194527430081380360) (lf 140203773452495) (lf 140203773452495)) (node (lf 15033171979) (lf 7969876246530466807864) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1122439) (lf 1035945568885194763) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 1144034160575987752) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 1130500272620437512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 8781325800401094754324) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (node (lf 93696104703966975552176150) (lf 9371810780636921724982) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126020867820241050) (lf 1130514567882424352) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391797) (lf 87971265249306) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 139651399532616) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526433) (lf 9372062984415078187066) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 6124985639985762959368) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 6789167522324991524902) (lf 3482023) (lf 3482023))) (node (node (lf 10773096719422698307588) (lf 963856089681149980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 972888033719779464) (lf 1008922872280514644) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2056439) (lf 7969885227341442498568) (lf 2056439) (lf 2056439)) (node (lf 864776899690758172) (lf 111063962566726) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 548871) (lf 136348770959400) (lf 548871) (lf 548871)) (node (lf 100066766635142) (lf 981879282806915112) (lf 100066766635142) (lf 100066766635142)) (node (lf 1679437) (lf 9150621006130030886998) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 614411) (lf 1117021358502264843) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 918828889500385324) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 16845471756) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 7453223277486374420500) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1035927977370370102) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364451359) (lf 1130534359494672422) (lf 69825364451359) (lf 69825364451359)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 14362214486) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 1053947873438023744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 6493974564656153624584) (lf 131407411962059) (lf 131407411962059)) (node (lf 126452897726475) (lf 118758396592166) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1597587) (lf 100064618741814) (lf 1597587) (lf 1597587)) (node (lf 10920724715757726105608) (lf 1053944574500093992) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5302214727) (lf 1144034160576168026) (lf 5302214727) (lf 5302214727)) (node (lf 16711884985) (lf 7453205258689818394636) (lf 16711884985) (lf 16711884985))) (node (node (lf 6346382602072256233604) (lf 123155772080156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148170915) (lf 1144008871808729132) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1130494776001740822) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 118757188632596) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 8486421110491804434490) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859779) (lf 1130512370469748792) (lf 1859779) (lf 1859779)) (node (lf 3375445) (lf 6272640672762163413028) (lf 3375445) (lf 3375445))) (node (node (lf 123705863954589) (lf 136354877866086) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 8265123239698251857992) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574827) (lf 6789149491433807593480) (lf 69826572574827) (lf 69826572574827)) (node (lf 13422878792) (lf 7969822198936891752496) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 10000375941) (lf 1053952273296474184) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 981901273039798312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916739) (lf 1117021358502314090) (lf 14295916739) (lf 14295916739)) (node (lf 1040481) (lf 7453277316283856453644) (lf 1040481) (lf 1040481))) (node (node (lf 1302663) (lf 15435874344) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 981883682330198068) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905638600) (lf 1130511268944838682) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3309867) (lf 107762206408726) (lf 3309867) (lf 3309867))) (node (node (lf 85232590831888008332066826) (lf 12885819456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341535) (lf 1008908578629353530) (lf 17114341535) (lf 17114341535)) (node (lf 129757540286628) (lf 5460866824533992112136) (lf 129757540286628) (lf 129757540286628)) (node (lf 3408231) (lf 792723700679311396) (lf 3408231) (lf 3408231))) (node (node (lf 11476967587) (lf 774704905331245084) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1008918474234003532) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654017663182) (lf 96766150443016) (lf 139654017663182) (lf 139654017663182)) (node (lf 15704580202) (lf 8781541992974418231352) (lf 15704580202) (lf 15704580202)))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 126451354222632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1130514566271811592) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 7231817312605183361044) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 11543642156) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 8486421108292781178934) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1130494776941264932) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 6272640667264605274138) (lf 3522869) (lf 3522869))) (node (node (lf 1279038238836817932) (lf 128656551526476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 900825486107148352) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 8781316786604770230280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506547) (lf 7453277330577507614758) (lf 3506547) (lf 3506547))) (node (node (lf 99517413499013) (lf 8634112140179386712092) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 9371981933915436531796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 118756383326216) (lf 2056419) (lf 2056419)) (node (lf 1035913683047514123) (lf 1071965570348073030) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1106053) (lf 918828887084204043) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 94565516541992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495237412451287052) (lf 9372062999808240975958) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130743) (lf 6789095450437302304780) (lf 16712130743) (lf 16712130743))) (node (node (lf 1663115) (lf 139647037456496) (lf 1663115) (lf 1663115)) (node (lf 91882494649641645491159056) (lf 963864885774172204) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 118211661586583) (lf 1130488178797658132) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 91269397528596) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023593) (lf 9371999931821271629878) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890961569) (lf 1130512369530224682) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227975) (lf 6494001599448057430048) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 1144019866925006912) (lf 13758931139) (lf 13758931139)) (node (lf 9224444023324234498218) (lf 6125057697579801018376) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 1105960) (lf 7305703380186586021930) (lf 1105960) (lf 1105960)))) (node (node (node (lf 872488965) (lf 918836583665713163) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 900825483422728232) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 6789140486433576091660) (lf 2056411) (lf 2056411))) (node (node (lf 7527046286980775231620) (lf 136349911810076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 837768494254080052) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1130511268676403222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 720658410059857942) (lf 3277089) (lf 3277089))) (node (node (lf 84023517546408279781031942) (lf 128655343566906) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285393434) (lf 9371864826031473524794) (lf 172627285393434) (lf 172627285393434)) (node (lf 15504007331) (lf 138001058086968) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 7453232293481722200100) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454621) (lf 139653681234026) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768159698950) (lf 8634085142770878251080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 91268592222216) (lf 62129856897103) (lf 62129856897103)) (node (lf 14227767307) (lf 7969876242132420296752) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 13221666949) (lf 1117004867103031372) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 981902372551442472) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 991297) (lf 7969822179145682452492) (lf 991297) (lf 991297))) (node (node (lf 1187857) (lf 17046683688) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 1116991671688364084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454554312) (lf 137999044821018) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3506477) (lf 118757322850326) (lf 3506477) (lf 3506477))) (node (node (lf 120409073885339) (lf 116561655005256) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565600006302) (lf 1035930176393625658) (lf 105565600006302) (lf 105565600006302)) (node (lf 13208400242012121219110) (lf 6124949611188743929864) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 108862657576996) (lf 3359083) (lf 3359083))) (node (node (lf 12013854883) (lf 9150404801462079504412) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188665412) (lf 9150639015030982262860) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 202317723713584) (lf 7231952413996934955016) (lf 202317723713584) (lf 202317723713584)) (node (lf 917515) (lf 130854232637496) (lf 917515) (lf 917515)))) (node (node (node (lf 79791760605864921497911300) (lf 1035951066443415563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 1117021358502264872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573217476) (lf 1130534357481406472) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211529) (lf 7969687075554907602964) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 105565196386356) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8043744286519220420662) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 1130511269615927332) (lf 15101305045) (lf 15101305045)) (node (lf 3473719) (lf 6494019610548032061466) (lf 3473719) (lf 3473719))) (node (node (lf 121506572230797) (lf 117661971955796) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 8634031095177303195712) (lf 14161584323) (lf 14161584323)) (node (lf 16711999689) (lf 6124994647185017716744) (lf 16711999689) (lf 16711999689)) (node (lf 3408249) (lf 7231952430489609371686) (lf 3408249) (lf 3408249))) (node (node (lf 810742502000967812) (lf 1053928082228723740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 120410416455883) (lf 1117009263874408532) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 8781623031379431981064) (lf 1859763) (lf 1859763)) (node (lf 1116978477548142603) (lf 130856380121176) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1597573) (lf 1144008871808172043) (lf 1597573) (lf 1597573)) (node (lf 31339370061863) (lf 98963563118632) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886822541) (lf 8634112174264247173210) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 84671790792716) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 10469310492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879678096) (lf 1008900882047959084) (lf 11879678096) (lf 11879678096)) (node (lf 9076770979996205891734) (lf 1130496974890811412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 7453277320681902964756) (lf 3277079) (lf 3277079))) (node (node (lf 117110136348821) (lf 128655075131446) (lf 117110136348821) (lf 117110136348821)) (node (lf 11511308769138242388008) (lf 7896071256936496496698) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101264032) (lf 1130534359763107882) (lf 15101264032) (lf 15101264032)) (node (lf 3408201) (lf 7453313356075991760928) (lf 3408201) (lf 3408201))) (node (node (lf 1302683) (lf 139652607492186) (lf 1302683) (lf 1302683)) (node (lf 14295834821) (lf 954873079682203720) (lf 14295834821) (lf 14295834821)) (node (lf 1941739) (lf 7231862342004387381256) (lf 1941739) (lf 1941739)) (node (lf 12080734260) (lf 8781478934883053535274) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1409392645) (lf 918839882200645643) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 1144019866924613672) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1117015860944175200) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 7969732107153134878732) (lf 1941725) (lf 1941725))) (node (node (lf 385055) (lf 12214255656) (lf 385055) (lf 385055)) (node (lf 1482805) (lf 8265042163909842763828) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 137998776385558) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 90170020102166) (lf 3162407) (lf 3162407))) (node (node (lf 963857191810515078) (lf 109964048269376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824091) (lf 8043744288718243676218) (lf 12550824091) (lf 12550824091)) (node (lf 1859781) (lf 138001997611078) (lf 1859781) (lf 1859781)) (node (lf 3391835) (lf 8781397866791225835556) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453079196) (lf 918820090991149084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127007486173379) (lf 8634112164368642523208) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324271) (lf 6494019600652427411464) (lf 69826438324271) (lf 69826438324271)) (node (lf 14362435670) (lf 118759067680816) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 73735) (lf 116555749425163) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 1035947767908483112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 1130491476527284232) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 118756651761676) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 105564659515436) (lf 2214731785) (lf 2214731785)) (node (lf 31339772698647) (lf 8264979114614571089974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275482) (lf 1130496975696117792) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 6789122479731647971354) (lf 3244337) (lf 3244337))) (node (node (lf 8043618171440365453450) (lf 126457259802696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139650460467358) (lf 9150639005135377612858) (lf 139650460467358) (lf 139650460467358)) (node (lf 15504007335) (lf 8781280757807751200776) (lf 15504007335) (lf 15504007335)) (node (lf 3506539) (lf 130852890460196) (lf 3506539) (lf 3506539))) (node (node (lf 8338730055520019054755) (lf 864776897878818844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 963886876006727764) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 7969822176946659196936) (lf 811091) (lf 811091)) (node (lf 16644137080) (lf 108864805060676) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 900799099506311300) (lf 1117015862219309152) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 810742498443296812) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 1130491476795719692) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178765) (lf 6789122476433113088020) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 117659824472116) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 8486484158687564480566) (lf 16577388695) (lf 16577388695)) (node (lf 14832803997) (lf 1130534359360454692) (lf 14832803997) (lf 14832803997)) (node (lf 3277113) (lf 101165404979226) (lf 3277113) (lf 3277113))) (node (node (lf 720662262378037388) (lf 128657088397396) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 981890279399964736) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 82472499068936) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 7969822193439333613606) (lf 3506553) (lf 3506553))) (node (node (lf 56628003282983) (lf 1144000075715706908) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410416439491) (lf 8634058128869695373398) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523817079) (lf 6789068428839538032652) (lf 8523817079) (lf 8523817079)) (lf 102263909990440))))) (node (node (node (node (node (lf 286725) (lf 128652189450280) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 900814488306286632) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478226456714) (lf 9150593984532266614870) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800631) (lf 5682272791614206427148) (lf 8523800631) (lf 8523800631))) (node (node (lf 106507) (lf 1117019160754192486) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1130504670935449612) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7969714097152671875092) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 9150593966940080570422) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701911) (lf 1130514568285077542) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 130852219371546) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (node (lf 46734143692867) (lf 8634112159970596012096) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407546245347) (lf 693629115714191368) (lf 131407546245347) (lf 131407546245347)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 98965375549492) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 1116992771199516712) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 9150639022727563657306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264353848) (lf 6789122472035066576908) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 95118293049477) (lf 112160655638556) (lf 95118293049477) (lf 95118293049477)) (node (lf 3959873587) (lf 1053936878321745964) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 107762072190996) (lf 3277083) (lf 3277083))) (node (node (lf 954862087049461892) (lf 109963645616186) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 7896107285733515526202) (lf 105565532897460) (lf 105565532897460)) (node (lf 6913024035) (lf 16845766704) (lf 6913024035) (lf 6913024035)) (node (lf 3440973) (lf 10738188320) (lf 3440973) (lf 3440973))) (node (node (lf 10625756950164884652048) (lf 139653010145376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 963880278936961096) (lf 14295801989) (lf 14295801989)) (node (lf 15906480301) (lf 8781388844198808289288) (lf 15906480301) (lf 15906480301)) (node (lf 12886007872) (lf 7305739412282139934768) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 10000343173) (lf 963880280480464968) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 112157702848552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6107619411) (lf 1117019159479058534) (lf 6107619411) (lf 6107619411)) (node (lf 140204511772910) (lf 93467883945996) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1695889) (lf 14362001448) (lf 1695889) (lf 1695889)) (node (lf 1387139475112755220) (lf 954862084565925940) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136904298930389) (lf 1130496975293464602) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 101165136543766) (lf 3162411) (lf 3162411))) (node (node (lf 50029725442067) (lf 123158187999296) (lf 50029725442067) (lf 50029725442067)) (node (lf 17114341563) (lf 8634058113476532584506) (lf 17114341563) (lf 17114341563)) (node (lf 1941669) (lf 2056286) (lf 1941669) (lf 1941669)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489772093574) (lf 9371999941716876279880) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144045712696983758) (lf 7231916385199915925512) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 15033524320) (lf 8781532985775163473976) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 1237127) (lf 117656804786262) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 123152819290152) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 1130504670667014152) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 6051225691885624573972) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968597014) (lf 7896107283534492270646) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1126020867820175514) (lf 16845635616) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3424565) (lf 7969714100451206758426) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 116561923440716) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 7527172407557188288576) (lf 12953460897) (lf 12953460897)) (node (lf 16577781927) (lf 6493920521460625080328) (lf 16577781927) (lf 16577781927)) (node (lf 3359091) (lf 6789194543922755797030) (lf 3359091) (lf 3359091))) (node (node (lf 10773132748219717271556) (lf 8634058096983858167836) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 891787499318853640) (lf 2023651) (lf 2023651)) (node (lf 900805696709787676) (lf 118760544075846) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 286739) (lf 139647305891880) (lf 286739) (lf 286739)) (node (lf 126455045701766) (lf 1008900880973791272) (lf 126455045701766) (lf 126455045701766)) (node (lf 42336231399437) (lf 9150639020528540401750) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114800375) (lf 6051225687487578062860) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155211) (lf 1117021359777448042) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 9150503889449974857772) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 137998105296908) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 90169885884436) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 9150620988537844842550) (lf 35737953542185) (lf 35737953542185)) (node (lf 105785658228184424395685918) (lf 1130500274902138922) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178821) (lf 6493992592248802672672) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 136353804124246) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 9150639008433912496192) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411962027) (lf 6789122469836043321352) (lf 131407411962027) (lf 131407411962027)) (node (lf 10470088732) (lf 130853024677926) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1597603) (lf 100064887177270) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 102262098051112) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 9372063002007264231514) (lf 6375989323) (lf 6375989323)) (node (lf 136905708208312) (lf 87970325725196) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7526974222789667537028) (lf 126454307012636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 9372062976718496792620) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882121) (lf 1130496975025029142) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 9932881940) (lf 3178785) (lf 3178785))) (node (node (lf 10256632915856606773254) (lf 119859250413626) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261812) (lf 8633995063081749282874) (lf 136352328261812) (lf 136352328261812)) (node (lf 1859747) (lf 1130514569493037112) (lf 1859747) (lf 1859747)) (node (lf 3391829) (lf 6494001601647080685604) (lf 3391829) (lf 3391829))) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 981894677446475848) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929871) (lf 7231871349203642138632) (lf 62129856929871) (lf 62129856929871)) (node (lf 13422911560) (lf 8781478938181588418608) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 11074117765) (lf 1035940071326973963) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1053958868151468072) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1144042956669190250) (lf 14295916691) (lf 14295916691)) (node (lf 1040449) (lf 96766418878476) (lf 1040449) (lf 1040449))) (node (node (lf 1695879) (lf 15704342568) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 8486511179185817124916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454570708) (lf 1130512368456482842) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375405) (lf 882787996645490710) (lf 3375405) (lf 3375405))) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114292407) (lf 9150593969139103825978) (lf 17114292407) (lf 17114292407)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 101166076067876) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 810733702350274588) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017630414) (lf 7969786148149640167432) (lf 139654017630414) (lf 139654017630414)) (node (lf 15704342539) (lf 111063023042616) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 40134926016521) (lf 119854284357643) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693907620) (lf 1117019159478976552) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237781) (lf 16845438984) (lf 121510599237781) (lf 121510599237781)) (node (lf 3416479) (lf 7305604288900155785236) (lf 3416479) (lf 3416479))) (node (node (lf 792721505079361672) (lf 136350985551916) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639143) (lf 918834387058524214) (lf 12416639143) (lf 12416639143)) (node (lf 14832853205) (lf 1130496975964553252) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 7231871359099246788634) (lf 3359031) (lf 3359031))) (node (node (lf 1279039888305586188) (lf 13691125836) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4765294659) (lf 918839884616663104) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 5682272789415183171592) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539315) (lf 96768163708966) (lf 3539315) (lf 3539315))) (node (node (lf 12148121765) (lf 1035913683719208988) (lf 12148121765) (lf 12148121765)) (node (lf 99740291233317385855918090) (lf 1053958868554301524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 9127575560) (lf 2056403) (lf 2056403)) (node (lf 1053928081825431559) (lf 118760812511306) (lf 1053928081825431559) (lf 1053928081825431559))))) (node (node (node (node (lf 1138821) (lf 981879282806915079) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1116987273641295912) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849541) (lf 1008926170815397978) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783975) (lf 7231817308207136849932) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155085) (lf 139646433361931) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108004270019068102) (lf 1130491477332590612) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 7969741118750436147220) (lf 3162391) (lf 3162391))) (node (node (lf 117110136283283) (lf 119858981978166) (lf 117110136283283) (lf 117110136283283)) (node (lf 11511056563710617616424) (lf 1116992771199991862) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101296856) (lf 1130514568553513002) (lf 15101296856) (lf 15101296856)) (node (lf 3260743) (lf 7969759139746015428640) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 9372062987713613070400) (lf 14295802051) (lf 14295802051)) (node (lf 9224444023324234301610) (lf 6272631650169745866760) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 327691) (lf 96768432144426) (lf 327691) (lf 327691)))) (node (node (node (lf 1409359877) (lf 1053944576715079738) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1053947873035026472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1053965465624068192) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 7231862344203410636812) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 139648446742556) (lf 253969) (lf 253969)) (node (lf 12550824099) (lf 7379562419573154644020) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 1130512368188047382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 12483166266) (lf 118209782145171) (lf 118209782145171)) (node (lf 172627285327898) (lf 8486457139288823463994) (lf 172627285327898) (lf 172627285327898)) (node (lf 15772442819) (lf 1130534360702631992) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 91270471270436) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454609) (lf 16643981424) (lf 123708011454609) (lf 123708011454609)) (node (lf 118210990497987) (lf 1008916275210747976) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826438324327) (lf 7969741112153366380552) (lf 69826438324327) (lf 69826438324327)) (node (lf 14228217940) (lf 108863462883376) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 13221798021) (lf 1144026463994478603) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1053959967663112232) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1130484879457419272) (lf 14698569923) (lf 14698569923)) (node (lf 925793) (lf 8781478918390379118604) (lf 925793) (lf 925793))) (node (node (lf 1140957193) (lf 98967589650476) (lf 1140957193) (lf 1140957193)) (node (lf 99517749035156) (lf 1144013269855240244) (lf 99517749035156) (lf 99517749035156)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 1071939182069006358) (lf 3522861) (lf 3522861))) (node (node (lf 6862900449933387776138) (lf 117661166649416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139650863153334) (lf 9150620990736868098106) (lf 139650863153334) (lf 139650863153334)) (node (lf 13208400238163494748198) (lf 6272523563778688778248) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 7969885242734605287460) (lf 3391851) (lf 3391851))) (node (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 1117004865827897420) (lf 13490512069) (lf 13490512069)) (node (lf 974947) (lf 7305739390291907379208) (lf 974947) (lf 974947)) (node (lf 1138800) (lf 972878680890736696) (lf 1138800) (lf 1138800)))) (node (node (node (lf 9740205152082650513412) (lf 123152819290119) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719403) (lf 1144042956669141032) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217428) (lf 1130484879725854732) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3227913) (lf 8781343814799604269076) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (node (lf 12282388647) (lf 8486466144289054965814) (lf 12282388647) (lf 12282388647)) (node (lf 15101305037) (lf 1130512369127571492) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 8781415875692177211418) (lf 3522871) (lf 3522871))) (node (node (lf 88521223348365) (lf 119860995244116) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 954868681635692608) (lf 15235326147) (lf 15235326147)) (node (lf 2040009) (lf 6493929528659879837704) (lf 2040009) (lf 2040009)) (node (lf 3424633) (lf 7305739406784581795878) (lf 3424633) (lf 3424633))) (node (node (lf 1368103) (lf 9150638988642703196188) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1144030862041284692) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1071931485487611912) (lf 1728691) (lf 1728691)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 918833289358835764) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 864791188308672552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 1035947768579670106) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 94568469331996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12886352016) (lf 9150593961442522431532) (lf 12886352016) (lf 12886352016)) (node (lf 1108004270018969750) (lf 1130500273425743892) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293463) (lf 96766955749396) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283269) (lf 12214730806) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719541) (lf 8486367067296275890234) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709823844512) (lf 1130504673351368752) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162443) (lf 101165807632416) (lf 3162443) (lf 3162443))) (node (node (lf 1302679) (lf 126458870415456) (lf 1302679) (lf 1302679)) (node (lf 117111478853765) (lf 8043744296414825070664) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726093) (lf 7305649318299359805448) (lf 15906726093) (lf 15906726093)) (node (lf 12214919222) (lf 107763548586026) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 2483134469) (lf 105562176880704) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 963880277192015912) (lf 129204227498147) (lf 129204227498147)) (node (lf 130855776895174) (lf 1144037459111051360) (lf 130855776895174) (lf 130855776895174)) (node (lf 16779149532) (lf 6272640659568023879692) (lf 16779149532) (lf 16779149532))) (node (node (lf 81605370723245044590002182) (lf 12885426216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1130534358420930582) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227943) (lf 6494001593950499291158) (lf 3227943) (lf 3227943))) (node (node (lf 963870385950048390) (lf 112163071557696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 8634040099078023069754) (lf 12550758555) (lf 12550758555)) (node (lf 1859749) (lf 1130534361642156102) (lf 1859749) (lf 1859749)) (node (lf 3440987) (lf 6789167521225479897124) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453079184) (lf 981870486713860124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 127008023044291) (lf 1035937872975020104) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203773485287) (lf 6789167505832317108232) (lf 140203773485287) (lf 140203773485287)) (node (lf 14630469643) (lf 130853695766576) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 188423) (lf 1117009263874179083) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1053962166686400552) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 1130493675550572552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 130851279847436) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 11437233557518980268054) (lf 837769593765707830) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1558295504352788506) (lf 1130500274231050272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 7231844337501482516506) (lf 3260721) (lf 3260721))) (node (node (lf 8043618172539877081226) (lf 128656283091016) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 9371999934020294885434) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 5682263782215928414216) (lf 16577847527) (lf 16577847527)) (node (lf 3539307) (lf 972867685774458916) (lf 3539307) (lf 3539307))) (node (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 9150548947436481200212) (lf 119310502109321) (lf 119310502109321)) (node (lf 811059) (lf 8781478916191355863048) (lf 811059) (lf 811059)) (node (lf 17046757502) (lf 118760409858116) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 900799099506311300) (lf 1053968763756265483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 819749697698054188) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 7231844334202947633172) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8634058111277509328950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1130496976098770982) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 7969822186842263846938) (lf 3359035) (lf 3359035))) (node (node (lf 990879889489084564) (lf 14227996756) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 675614717204676616) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539321) (lf 8781478932684030279718) (lf 3539321) (lf 3539321))) (node (node (lf 56628540153895) (lf 9372062967922403770396) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 981902374027870294) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495)) (lf 112155286634507))))) (node (node (node (node (node (lf 548869) (lf 9060614184) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 918828887084204072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 9371954913417183887446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 221195) (lf 1144040757645852683) (lf 221195) (lf 221195)) (node (lf 26941055115281) (lf 9371810775139363586092) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 1130512367516958732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 6125057704176870785044) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 9371954895824997842998) (lf 35737953558569) (lf 35737953558569)) (node (lf 69825498701903) (lf 16845684774) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522875) (lf 972862188216320026) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 1035933474928508992) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245323) (lf 6051252706886319079432) (lf 131407546245323) (lf 131407546245323)) (node (lf 1105931) (lf 7969885243834116915238) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1597579) (lf 1116991671687872523) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 981886979388424232) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970472097415308) (lf 9371999951612480929882) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130777) (lf 7231844329804901122060) (lf 16712130777) (lf 16712130777))) (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 9371999926323713490988) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1130491477466808342) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957683957892) (lf 112162668904506) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1116998273120780468) (lf 8265042167208377647162) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892579) (lf 138000521216048) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 130852622024736) (lf 3457357) (lf 3457357))) (node (node (lf 10625756967207516225552) (lf 128658296356966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7822338331541218279556) (lf 9150548940839411433544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999)) (node (lf 12885426187) (lf 7453313364872084783152) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 11074084997) (lf 981894679258415176) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204810) (lf 1117004865827602472) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14430150867) (lf 1144040757645934694) (lf 14430150867) (lf 14430150867)) (node (lf 1040505) (lf 7969759128750899150860) (lf 1040505) (lf 1040505))) (node (node (lf 1302667) (lf 14630469672) (lf 1302667) (lf 1302667)) (node (lf 101716973740197) (lf 963869283820683316) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762026697) (lf 1130500273828397082) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195179) (lf 7969822184643240591382) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 126456722931776) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953510047) (lf 981886980865081402) (lf 12953510047) (lf 12953510047)) (node (lf 1613989) (lf 16846274670) (lf 1613989) (lf 1613989)) (node (lf 3342687) (lf 96768029491236) (lf 3342687) (lf 3342687))) (node (node (lf 2886000675) (lf 8043555121041219354652) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1144024264971518024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139654017663206) (lf 7305703361494888349704) (lf 139654017663206) (lf 139654017663206)) (node (lf 15436144742) (lf 108863999754296) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1368199) (lf 1117010364392734806) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1117015860944044072) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 1130511267736879112) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 6125012668180596998164) (lf 3285391) (lf 3285391))) (node (node (lf 10805715081) (lf 126455380754476) (lf 10805715081) (lf 10805715081)) (node (lf 12416639155) (lf 8265042165009354391606) (lf 12416639155) (lf 12416639155)) (node (lf 9224362949183415074970) (lf 137999447474208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 720660609083113498) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 117661435084876) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 7822320312737077985344) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (node (lf 3391859) (lf 7231916401692590342182) (lf 3391859) (lf 3391859))) (node (node (lf 11611185315) (lf 1008892085954936860) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 8634112170965712289876) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 111059801817096) (lf 2023635) (lf 2023635)) (node (lf 981870490002604060) (lf 13288325190) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548883) (lf 864785690750451719) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1035922479140667432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 1117010363386036310) (lf 182524098199620) (lf 182524098199620)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269899) (lf 136347495825419) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 1130534357749841932) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7969732111551181389844) (lf 3195157) (lf 3195157))) (node (node (lf 10182836931262867980292) (lf 112162400469046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 1053942375879884854) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 1130504672948715562) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 6789140497428692369440) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 139652339056726) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 9371999937318829768768) (lf 13490495683) (lf 13490495683)) (node (lf 131407411765419) (lf 7305631303900850290696) (lf 131407411765419) (lf 131407411765419)) (node (lf 10469212171) (lf 972868785286086694) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 7158066364012550996100) (lf 1116992772475125814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 1116994970222805032) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1035951067114553440) (lf 7449731147) (lf 7449731147)) (node (lf 2089211) (lf 7969714092754625363980) (lf 2089211) (lf 2089211))) (node (node (lf 7527046280383705464964) (lf 128653330300956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 8264961099116549947444) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332425) (lf 1130500273559961622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 6125012669280108625942) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 123157785346106) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 918836586081779770) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 16845832248) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 6789149506826970382372) (lf 3424597) (lf 3424597))) (node (node (lf 106113677893777) (lf 15704391786) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 9371927884122838220872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 7305658325498614562824) (lf 62129856929839) (lf 62129856929839)) (node (lf 13691347020) (lf 7305793455477668479024) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 13221601413) (lf 1053954470104891403) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 116555749425192) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 9372063010803357253738) (lf 14698602707) (lf 14698602707)) (node (lf 991345) (lf 7969786150348663422988) (lf 991345) (lf 991345))) (node (node (lf 1695903) (lf 917544) (lf 1695903) (lf 1695903)) (node (lf 101167217918116) (lf 1008905280094470196) (lf 101167217918116) (lf 101167217918116)) (node (lf 1117012018962530504) (lf 1130514567479771162) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440941) (lf 108861718052886) (lf 3440941) (lf 3440941))) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114292383) (lf 9371954898024021098554) (lf 17114292383) (lf 17114292383)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 7969822192339821985828) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 8633895967397272535068) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1035940071998275660) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144045712696983758) (lf 792708307516522504) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 15704612970) (lf 118759604551736) (lf 15704612970) (lf 15704612970)))) (node (node (node (lf 9740061023700435124228) (lf 1117012562409111563) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 1144040757645852712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 1130522262853320712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 7453178241490100633620) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 9150503894947532996662) (lf 12416639127) (lf 12416639127)) (node (lf 14832853197) (lf 1130500274499485732) (lf 14832853197) (lf 14832853197)) (node (lf 3408183) (lf 7969741122048971030554) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 136353133035596) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 9150503900445091135552) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 5903633718300100444168) (lf 2040039) (lf 2040039)) (node (lf 3252619) (lf 7969786164642314584102) (lf 3252619) (lf 3252619))) (node (node (lf 11611185285) (lf 9150620974244193681436) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 9150639019429028773972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 130851011411976) (lf 2056371) (lf 2056371)) (node (lf 1053928084040663068) (lf 13556760650) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 1144008871808172072) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 9150593986731289870426) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783959) (lf 7305604284502109274124) (lf 17114783959) (lf 17114783959))) (node (node (lf 42334217805837) (lf 1144050653250650123) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995944592) (lf 8634058105779951190060) (lf 105564995944592) (lf 105564995944592)) (node (lf 972895731106496662) (lf 1130493676355878932) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211543) (lf 7453250299084138692628) (lf 3211543) (lf 3211543))) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (node (lf 94300641436780481776877608) (lf 1144014369366868022) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 123709823844512) (lf 16845717546) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293511) (lf 7969786161343779700768) (lf 3293511) (lf 3293511))) (node (node (lf 1319071) (lf 14630649946) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 918844282663174216) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224435015574619766954) (lf 6493992579054663139336) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 1138728) (lf 7969786166841337839658) (lf 1138728) (lf 1138728)))) (node (node (node (lf 2483101701) (lf 1116994970222805003) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 105560632983592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 9150639026026098540640) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 7305649320498383061004) (lf 2056429) (lf 2056429))) (node (node (lf 385041) (lf 11543085096) (lf 385041) (lf 385041)) (node (lf 12550824083) (lf 864790092018352180) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 1130514567211335702) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 6272631657866327261206) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 8634031091878768312378) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442787) (lf 16845930564) (lf 15772442787) (lf 15772442787)) (node (lf 3424599) (lf 7969741127546529169444) (lf 3424599) (lf 3424599))) (node (node (lf 864779649745649808) (lf 17046683760) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 118211393167559) (lf 9150593976835685220424) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076833871) (lf 747672311242735624) (lf 61030076833871) (lf 61030076833871)) (node (lf 14362402902) (lf 7969885249331675054128) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 7231862348606289805445) (lf 963886877550231636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 117655261069352) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 925761) (lf 107761535320076) (lf 925761) (lf 925761))) (node (node (lf 2214731789) (lf 100067101294636) (lf 2214731789) (lf 2214731789)) (node (lf 101167217803412) (lf 9372062981116543303732) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232909840411) (lf 1130493677161185312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 6051252716781923729434) (lf 3178801) (lf 3178801))) (node (node (lf 8043492070650799079562) (lf 119860189937736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139650863153310) (lf 9371981919621785370682) (lf 139650863153310) (lf 139650863153310)) (node (lf 16040911075) (lf 6493884492663606050824) (lf 16040911075) (lf 16040911075)) (node (lf 3441003) (lf 118758262374436) (lf 3441003) (lf 3441003))) (node (node (lf 12013887651) (lf 837755300114546716) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 1144026463994773580) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 7453313342881852227592) (lf 974931) (lf 974931)) (node (lf 16644104312) (lf 8781623057767711047736) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 9740205152083120300038) (lf 123152819290123) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 136347495825448) (lf 3288719399) (lf 3288719399)) (node (lf 972894631594852500) (lf 1130485979237498892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 963870383332311094) (lf 12282388631) (lf 12282388631)) (node (lf 15101304989) (lf 1130514568150859812) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 7305703371390492999706) (lf 3178809) (lf 3178809))) (node (node (lf 121506840682645) (lf 123159530176596) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 8043744292016778559552) (lf 13624729795) (lf 13624729795)) (node (lf 16644882632) (lf 6789077433839769534472) (lf 16644882632) (lf 16644882632)) (node (lf 3449251) (lf 7453313359374526644262) (lf 3449251) (lf 3449251))) (node (node (lf 30239321546787) (lf 9371999917527620468764) (lf 30239321546787) (lf 30239321546787)) (node (lf 129206375243971) (lf 9372062998708729348180) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126035161941164210) (lf 6051198665889813790732) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94560953106443)))) (node (node (node (node (lf 1335431) (lf 981883684142137396) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 954863182198259752) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 9150621008329054142554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 6051252709085342334988) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 9371954890327439704108) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 1130514567077117972) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162395) (lf 7969786154746709934100) (lf 3162395) (lf 3162395))) (node (node (lf 810733704834072708) (lf 136351656640566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 864793390553235514) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 107762877497376) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 128657893703776) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 8265105225299742343240) (lf 13490495621) (lf 13490495621)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061)) (node (lf 12214951990) (lf 108863060230186) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 4630618117) (lf 105562445316160) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 1008916274136809512) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7969741114352389636108) (lf 2089087) (lf 2089087))) (node (node (lf 1187979) (lf 13422362664) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869924) (lf 918833287546896436) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136904298930391) (lf 1130491477735243802) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 6494019608349008805910) (lf 3260711) (lf 3260711))) (node (node (lf 963870386419851398) (lf 116561118134336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1126002723126591642) (lf 963872582355566650) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906660517) (lf 16845979722) (lf 15906660517) (lf 15906660517)) (node (lf 3473755) (lf 93469494558756) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453062800) (lf 1053928081825529884) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7896134315035445444742) (lf 9371981927318366765128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407411994831) (lf 93467615510536) (lf 131407411994831) (lf 131407411994831)) (node (lf 14630871130) (lf 1071953475720167472) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 319495) (lf 981902375571374166) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 119854284357672) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1130494775062216712) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 972854491634925580) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 112161729380396) (lf 3288604689) (lf 3288604689)) (node (lf 11437512781245968695334) (lf 9150422830154240180278) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 121510733373595) (lf 1130504672277626912) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 13422690376) (lf 1286173) (lf 1286173)) (node (lf 35737953509409) (lf 1116994970223247418) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911047) (lf 5903624711100845686792) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 1071946878650400804) (lf 3285391) (lf 3285391))) (node (node (lf 29140078370853) (lf 900805694897848348) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 981901274516242516) (lf 13490495625) (lf 13490495625)) (node (lf 679987) (lf 107761266884616) (lf 679987) (lf 679987)) (node (lf 17046683659) (lf 13154107460) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 109960357789828) (lf 126451354222603) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1130494775330652172) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 981884781841825846) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 1130500274633703462) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391803) (lf 882790195668746266) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084556) (lf 136353669906516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1008911877164236864) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 5903651732698609958920) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 810742494416699432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 9150566962934502342742) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479)) (lf 117656804573224))))))
set_option maxRecDepth 524288 in
private def p30416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3392407c27d011218cc318880f197e329c67380f500ba10d487f80bd19c61a1c81f866319c21a6486ac4850265203e13e80890c5e435436b865b0d061b1411b90e706be203c54385b90179439e6588d3300ba10d405e50d584fa0a3c1af8d2e9453065c0cd819d030a18d43178d0d198a32b468c8cdb04f2021c07a805d086a037c05e86870cc61a64514836921ce0d52514c0670cdb0bb4105400b8c6e0234879826d1a8e18cc3188019005200b485f866d21fa030c0678185032e02bc05584090816057c005819d1451002e01490bf0382006431b90f304da019c044827d21ee01740059103198e349c69180f5086a135c2bd83ed21aa052a352c75f0d49440e111824f21fe440603c8c6aa1ff09f404486330c6210bc2bd8a97046e1b1c32f8685017a037c65f84d719cd002e6778cc119ae33e467b80f501be002a87ec0670c6a18bc1ad82ed210601e487dd0f919de33c41138c5ca1f343e463182251a3943e6111822118c943de31b90f304da18d431790f506b60bb417c8cb1195e088465450f5805242fc01686330c62033c0ce8409195e32a46528cb71976093c2bd84d7152d28a687a8cac8cdb006431b808d21e609b46a386350c5e17bc33682ed05f2082416788151452283c6768cad1a1e420c05780ab081643dc067835706d205d464d82bd1171420e31a862f0186038c84150f7811a00b43198631081200a485f90f3198a063400c8067015603440af819721e928a6318862f14d229d42d88a70944333cc62e83cd19e9283e31a862f046228c42da8a28902b18c43178a11142e16d4507466d805242fc01680190c6e0234879826d03ea18d431986310c5e0d5484a835b06ba02bc05580cf030a06740cb840b02be10241b482ff0cda32bc6568ca7197632a46528cb704f2022406f843509ae093c40a909e8cdb18dc136863100ba43d4515857b0cda2882515c27d0112348c67b8ce31a82093c06f8435213d19b631a86330c6218bc2bd8a111456297453a82a50c0a0b7c377866d0dfe0ccc26b8cf9049e349a87accdb1a1a331468c8d1501be09e404380f5001710d426b800aa1e718d431881d1049543c631a862f06c20bb41aa5039a0720a3a877c27700be18d431780bd213e1a1c1ae866306aa1af416c81fea1db0d74875c2d906a943a610590e785b204b2872c18d0259438e0b890cea1c300d403750df851e40e40ff50dd8efe1aea86dc6370c6a18c413782730ccf0244333472184e6199e0e5824a87d31dfc387400b82961a84352865f0cce1a1439080bd00160fa286cc1970c6a18bc86bc36506ad4356352875f0e414346044827506be037c86850858c6a18bc84250d38c6a18bc1ab80d106ba10a4868c1a3017a426c35650cf8c6a18cc866c08f02b1432e31a90c98c5e0d6a863c5ef0bc6019403382fd2131431631a862f032e0d8c1ab50c381ea02f434186850d0e196c32f86630d5a1a8434c81a50296140409750c181c201e285fc19b20ed42f607b8138a1771a6c3af86bea173037485bc12d00de42d634a877f0ce142ce0d1810f0d5e1a3e3c0868ea163011c03c50af8c6a18c4856c091048d42ae02180788eab1e0c3aa50a985de04e2853c0e50535429636080bd0cd61a2a850c6350c6642821eec3dd211102ee04790a0817302ec05c90a3838e07fa850c0ff02b9427e147909d817a1b5c84dc77f0d05350e02580aa9a7b18cc3188431085a34f481f8d42a13318d431780cb06b5425e8408078a12b18d4317909381860d6a848c067211f0724105508d833a04e2845c21d116d4226031807ea10f019c0e4820ca10b03a4841c36906ad420631b85eb008e01242a5507f803600b40f94aad955a1924554507d81d20a6a83cc6390bda41e283dc0e700f141e61cd8472a0ef18d43199075811e0572839c6470c9e2aaa838c5ed0bc612641e1506f819e0d5a836c3970deb13e4239466f8cde1bd282fd05f0df941ae25d862c83ab074c0ea85f6a09b13f482650698ee6419e3c186e2890f181c1d68486a0cb0a9c16850638c260c843165061839e00ba376c7850dd9417e3c286e0a0bb110c22f505b8b620eb47f45059854207f416f47698ed21782397c7770e5d1ce639c87850d4d415e3a087490e0941563c28738a0a706cc28e505189ee05fa372c7770dc9413e0ec8244a09b06bc050817ea09713e42d083a108394126252904788821172822c01700560e9a821c06301d201e2820c06307c201fa806c377201940fe049843706ee102281ec0f7023d40ee14890398d761dfc36b433f8c6a0cfa81bc62f0c7940d606280cf037101ee03180e700f540ce3af869aa0630f04817c5590ac617da816c2a9059d40ae06480cd005d073e0e681cf0bed125e30d849700d210dc1e0502980d210dc1df5027859a047a812c62b09a5408e07e8458a04313d4211501f8bca17c424c501d81ce406e0318078a03303dc09041bf89ea109a0ddc1bf018606ea80bc5a50c794056306862ca027018c074807ca023018c1ef807ca01f03ac1b3829ca01b024c21b8400893b12742f38496a01731ac26b8c70a013114422985f5059e401e0f881e9005d401627e863ca007074412150018b4a3ffe27a863c9ffb0f9c26e4ffb820e055a7fccff917c6129c6014ff9895612c45ed4ff7889611340174ff583da286a109c1d104250c2618483131445) (ReplayFast.packedGroup 6 0x18d431785ef0bc6065c86282fd06b5427684e82908c83190461350d1809a02aa36fc6df0d7942e60d98368a07734146358c9d01ba40ea04dc18702c602f404d90b18d061dfc33d4b518c6a18c43178b570b562d42850c6350c6630745a9814713d9420e31c8043008a0602550c5ab1541347e331868701791c5e36087450e2d347602f80611a05335e0e0824a993b071c1004b7782ea06da58dc6350c5e17bc2f182fd06d20d5252ad077145300a4125467da1c633721f5c6330c6210bc2198d23207e348215ec08f2141002e4d489b70b6a26ba004c00921b642bc0338d470c6a18bc2f7800b0cfa34346408d0f04f2021406c83eb032e0d5c1ad82d905f232b44e28a29057a347483b90cf02de2ddc00b802905a209540f98cec857b017415e4a29886a34624e2c0ef01ea42fc66243eb9a1a036404282790c6a18bc1b48cdb06aa0d5c17c8185033632b468c83eb198919f66a380090016436c31c86350c5e022413e8d250cfa0da41aa835705b20be40c2819b02fe2c6c1288a55086a28a406c8251193a329c652835f138929566738cd314aa27160b189c4993b017413e8089017a1a1c3318699025a327407a8cd2993b01743198631025a04c400680f5090a43fc666903f199d2c6e63d8c77191a31e406f805d086a2c6a33ecd251a8e002400590db0c6a18bc0cb835706b60b6417c867d1915205e53882311459203e0378003025919f6318862f04a219f464e8cb100ce01d411080e7216232a233ec25104fa0224033867d194234bc113880f01ce31b2407c0d904a209f40448631101e034400a8093102e15ec880480f81ea063402e8429057919f61ae80670bde203c6649077219e05bc00b802902be06bc168807903e619f4678480f80ce2ddc650822719ae316466080e7008e203a650c6310c5e32765088a170b56284a5bbc35d0bde41dc867816f002e00a40af81af05a201e40f9867d18ba089c45b467d81b200f487c8099051e19f43c086d8963703d415e4a2b808a01e2336c04500f50fae21a81632185002e86d90af00ce18e431a86330c6218bc17690c506aa42541ad820b06ba031c06781850336006401681c1039205fc204800b07d633746638c8319de34346938d2302c6135c12989c687d701741f5866d21fe093c1288c7c8cdb017467b910314550fae31c817f0c6632046768cc519b6345468c825502c6135c4e3400b833a031c85790f519590026033800b039219b40058d470c6a18bc8418009030a06740cd819706d20d5416c83ea857b0af405e4a598ede1a6251ac6310c5e2e4c5c585b5170d0fae1f583690392019c1068d250ace28d251dc0df06be427a51ac5ed0bc6127c51a8a3b14aa29642428ca706be32c252ccce106be34aa52acce706be34ca51dc6310c5e295452c85ab14ad28d6318862f146a28ec2d58a36945309e46588cdf1992017407a80df025a439c4ffc6990dbf1dbc34343eb86d2023487981c9009a019c1068d250ace01e42f685e3093e197c31a863300ea01741f58c5b18b231a46328c6118e20d7c219848516362ddc0a390d087d7017413c80dd044e332487380f5057b1a24819812c8013420c00581c9009a023487980671a8e18d4317835706b603441ae836905b20be487182bd049a197c004820d07d6203c69282790852019c2b3807900ea017407a8c6d01ba089c05e8d2b0d0e198c34c8133090a34ca335c66b0dbd203e6648cc7044e01e462c43eba1f601e403a818d1992089c62c40759962089c62b4009801201d46698191194901d60c6818f1975002616c86330c6200246638d0d195e03d403a903f1a46441469340759a420174033807918c604b434a865b0ce2151c68f8039079a01d2004c65f08520024033807907d5002613c86330c620a3c84f86d700120174030865b195a32d4362903f046e15ec65b465f810e022466243eb81ba31b215ec1c9009a17bc87b82d103e5002e04690f300ce351c31b86350c5e17bc136800b101e0d5c1ad835d05b20bb417c82cf21060da406890e3145243dc32f83eb13fe328415e8cb1193a3322650cc91192632760c680f5194242e469743eb998232741f5465f8cbe327468e824f21f7331c0c68cae9a3b33140c68cac993b32a40c68cc08cbf18dc136836921ee17bc167835d193a197c66083eb810e0faa64eccc719de32bc68e8c9d01ea42e287bc08d02ea350a85cc05d057a0c540968697992e1bda32fc08d049e33146568d0f00ba03d432f80ab0062010c85c8c608cbf18c4317817519360af448089030b56241a1f5c4290c6e09b404685ef0bda33bc6548cc119da017407a90f7015e02ac2058175021240ac1b583f1025a33dc34b857b0cbe1c7c1f550f780ba00c402190b918b9325e3bf8694945318bc31a835b05da43f402190fa901f002c31b808d21e609b40338d47018606140ce819b032e28a4044827d192e203c10582ed215643e266bccc90442331a64bccef1952330466b8cf901be10d4861808d02be0584055804b192d203e6a3808d21e6002c514827d0112065c0ce81850186203c66e8caf1a4e10d484d8c63008643da882c57b09ae2972861c05d218543de0338078a137017401b80db00de02f484d8670901f351c04690f3001628a40e28197033606740c2863704da019c127866d21ee18d4317836906aa0b6440750f781be)) (q (ReplayFast.packedGroup 6 0x422c318864706661c043bb86f105be07f487a8649189543d631886490ade310286ac62f0c6226ca4cac6330bc618bc31885ed136626542818509133e43544c450ef8c5e18c432689b2a1ab12fc24c47758eee1dd2862d0a9033a0af4177813901ee324a854cca5102a324284fccb1057a3322396c7830e59427615182c0a12f0a8c199508b8c622332842cc9d0b8b15342e2508385460afa840c08f0c6218d412350398c8e26c2805c19b06b5350e0ac8368857b066415e4ca1854a0cca0acc0e321ed02d60ac8d47016a328263dccc50af6333a05ac28102b2002405a821b1a0d02d605a8d2e9417030c073908482b302d463d8a0b1a86340410a821d19e205646324d43843608841138ceb18be056602381589a27402c62c4c7987ce34fa505cc790bc617bc317863506b602d463d82fd057a18cc3188a0b0b9610e46a28d3f09ae334263dc62f0c6215842e34c79816a0a043178631019e06740cb85cf0ac22c6a534c27504ee33f2506c05d1a32344c4e2819121a902d614080b5222243145068c7918f6350c1768cc32072317c1118ceb00a2142c0148a68a07301140ac4d43816a0a048888c998c5e18c431a87f78fee0d6a64ac431085a443263dd0c50c7218bc31a817d18f6019c176909506b6082c0638019015602e444e4c7b8c7205f466c8cc31932058444e4c79850244443178635033642fc1ad83570052005c176831d02b2317c0f9822319d5283605a8c790c66282c3178a17218a18e431a80cf06b614641768a0d0a06342263cc0b5050231d688888e58c5e18c42e5481581f242fa0fac0c3018e350a05cc0b903ea31d40b08c7883eb059c0b18c928173325465f816518f502d605a81f502b2005c85f88b7042a02e20acc0630c5e18c403c80c50b9502e631a88d90c66239402390831982051c44e40b5816a07d486290af0c7243f40ac8017217e197c40a80b9043a447c62d804d00a205fc6298c5502ce2272553c065033a42a20acd0af02b242fc32f81f5218a43f405a88150172087488f8c5914d318e4319862f0c6a17b447788e511b2191c0a388ed113a18ac0be82cd024a151c2394815a116318205cc62f0c62071c05c90ee82b307d4317863102b21fde06785ca8a170b340f94159805207d486290fd016a09dc02f862f0c6218d41ad835706ba0c740f9911f0fee427c05cc4290b9502d68628277215e18e4319862f0c6a061405a8a6906b60d5c16c82ef06ba0c74679808f20ee0564014801d002e03e40c181f32182447c81c80b883eb1b140c281f500c6205483b801720f61b140fa8815030a41dc07c8017011e18cc31a815900c618e4285481580c6061440a801721062a5c8548cf2952f0d8c07381b6902b018c80e8cf305de425403c479585464422285d0c1030507d636286330c5e18c40fa8a9714222a9c10e850b18e107d636281851a8e09dc0fa805f215e18cc2f585e30c5e18c431a90c514d215ec40a8cf320ee00a400b835b06ae0c740f9911f0f2933ce87c8ca5030e329a40acd47215e1b148628a690af6061415e881514df063c0c38ce6902b07d431985eb0bc618c462c8ccf043a40fc2b6881494d3061466d81870312331415e8cac8f2b205450b854d0ada16ac81f903a8d8b0a0403f465b8efe1b1203fcd472222017c13c80090bd6178c53480df0f2a449c537808b017a1a0c32d867b210215b403f80310086011c02490db215e198c40a821518fa33cc206809c8cc7447487a8c8080ff17ac53487951a8e44448938a6f00be037c13c808b017a420434386630d7a018c0cf86370c6a18bc03c807f01864254070835705b2436c18e90af07be152c0f98029038242fc103854f1a26321c12890fea103018c84083d900fd29be3ca80630c7218dc319863114de34fc0498409080a006c1b890c1084d4106023904094df018c06290968f2b351c8888a6918da0874318862f0f2a29bc46985b9119929d631986311a2a40fc6894a6f843a037c02f82790c6218bc05e86830d0e196c33186710d7a01bc46988cd000a16d41004a0f80be09e405e86870cc61af4341865b0dae18d4318862f038e327485190ef0a9a0b64507835514ea0d742d8829294d3444402f8d4704f2002431986310c5e17ac2f1911b218a43f462d821d2252338c81f856d19c210cc2a7880114d229bc89585ab19b6283c84e512980be09e4045842f017a1a0c343865b0cc61b5c35e912919b644ae04886350c62091c125824d038243ba894c05f04f218d4318862f0af6428c64e8a7505b216c41aa835d0525449e2178435086644046a05125838e153c103512380be428c102854f1a2544863b786bca23f085410e8c5ca23b09541288ceca237018c672819706c6039c0db80792106005c83b51138c6a18bc88951198d62445e3b78674a22b017c10e90e0a2270674177835a94ab18d43188083010e02246618cfd03362952888c0091a0d340e882805d0c6a18cc318862f025a04bc16c835506ba069c68484850a0214146818c27207e15ec682510f8c6618c42178433221b341481f8d02a217017405e89ff0265441607780f52209442615f9107a0be0cca37ec7850df9441685f8cc2a207033c1ad51018c6618c481f8d38a1fb037c06e8c5aa1f7135c68c50f98312063465f50f5849e31f2589c6310c5e2c4c58785b116111b8e37182bea1cf) (ReplayFast.packedGroup 6 0x449c34d81630ebe31fc344913f017a33f413e85cb1a1500360988001019e31d2000c0db0336061406780c700b618cc318800d040617141f586b10d661dbc3af86610cea1a6435e86890dba0004037821d03f207dc6638d27010e03d405e8011085a0dac8a4400181b6061402d8001000604bc03b821d03f2349c05e8485085a4404691407788fa036c06780cb00b601dc1e482930cce349c13d8c9d090a15341e28d208527001400080db030a033c02d862f0c6209dc14980bd040216cc34ac5cb1a8d0fae10180db030a016c0d1815f07d61a5434d877f0ebe19c436b86890d7e203c0378031000200140198d25030a033c06180c70c5e18c413b828f052602f4100824d0b6602ac2e58c8e901f087469243eb830a036c0d3862f0406066c02d863307d608746638d2701ea04bc280850513350fae0c280db0346057c0d385c50c6a18bc00682d906aa067c10183690336016c40780f5025e0fac6a2480f9982334c1f5812f01de03c464985cf80a2409a2e2c6350406036c0cd8185018e016c3188219144219c433a877f0ede1a5435886db034e068c2e28cc704ee0a3c126824f048e33122e2c15f030a03d40b08163025e0fac6938c8d194609dc147824d03e90fae319862f0a0214145314203801a0b6c16c89331a5d003606d819b030a17141f58203198e330489b8cc504f6003410f8cc906c2173a1f5c1850b8a036c02d808701ea44c489386950d36057c0b1877f0ebe173c33886890d7e28841f58361101d288602d8219006e01ba407c0db030a203c63e8c85226e087c640827b0019203e8688b1b043e33c2141c0cf11c904c6317863506ba43ac1ae80db03360614061805b0262173c661808722621a5434d877f0ebe19ec3388689101e02f41418ceb006e01bc111822519fe340414b9143049a288463f428381b6030c063805b050601bc018803318fe43440558cff04c229a2141c19b1986021c1ae80db01860a0c67f90d1052e31fc12680331441203e64a8d088b9f066c0c280c30b8a173c14e8cc68407036c0cd8185019e016c31786310432070c006880f04fe1d1466a86c10405173e0c285c50b9e036c02d808722621a5434d877f0ebe19c434486bf2212320c1f58033043201ba2e2c0db043a09dc00642038b8a080a510c1630131173e06d81850186016c510808722621a5434d877f0ebe19c434486bf1636087410c829d07d70614067862f0c62199c0e3827b017a081c1f5854d0b9e34a2098c35d033e066c31c817f1a0e28840438639033e066c0bf805b030a288489886950efe19c434d875f0d7e2c6c10c821d0d321dbc35180f502be04c40a584d71a4e43dc67c4b1b81b60614067805b0c5e18c4006806f04ee09ec13f8005006e199c101913f0a9a173c68d4a2181b6066c0c28a21001a09dc13d8cc7227e3312510c19b043a086469b41318336061402d86330c6228843af869b226204c4667903f199a12146694a21833e036c09586771636288269bd0f9198d2c6e35f8639033e066c0bf80cf018e18cc31880391636101420b8d36963700dc0028cf722ae087458d515781b60614067805b0c5e18c4006820304fe15342e78d46944318e40cd817f02fa016c035806f00e2087410c8a2119ee2c6e87b8d229443012c06780c70c6618c481f84050812105c51080a9005a43dc2858b1aa2ab19640d2515381b63392215c0cf0c5e18c4215842f1a7635242b5c56b0b9d325631986311929454606780c700b601ac319863119ee40fc2048cf506d60dc42428a21075d453e2a6820ca16f033c69ec62f0c6215842e74cd7818e18c431a90a303fe335c66d400d80b6203c3a286c103fe003400290b6901f016c33c869d101d1b7e21a8d3c840b1b7c102514da27e31da805c6330c6210b42188cb7207e32d2677c62f0c6a402a333c6310c6a33bc3338d0ca2970bbc4995137839644da8a4c4091a45451e0e5826ea28b03dc55347198e121c628a1c0e522830d8414e513f811a18c431a825f048d44f68349082a16342c405e513b809a09840e581f2a273024487951378c6218d4048825d0491446688c81a2a26b188c194513381ee4236032908ca26303d4096512f888a140426d512d8c5e18d40cd8356a253022411a46e38f061b8a88ed07701f2060a674c029217d18162e58ce8864301fc302832122391bfe3c186fea24f016c06d8189034604b452c86b0a23b17bc2f18cd1057a01fc86382fd217e00a4106862f0c6226cc323856f136141ee031804520f5446e075829ca21b0d5c884c0c3053943fe36587450d0143e666090f781ca099414b50d1811a039413290d0a1eb436466346058c5e18c44d9864d12910c861908604a07340e44d950ef920225ec08688ae8cd31d1433450d58452432e37386c38ec61b0a845c0c3019628aa4cac5cb197924ce317863506c20d5203fc6310c6a24cc318891b21de01fc318894880ff01fc4ca908aa18b065c1ad508f832e43642f78815217e438c1688029002e436c0f9508ba132432c0cd819d1992329416d908f19852656317863506b6422c0cd819d19a62654194508b8646181686a8631207101fe877908b0bde181416782d5021643d41b1881521320d8486290f91982331c10a807f1986158410850f5865618c419189488c0b181484586310606240239dc7830e75181686a8605054a))) (q (q (ReplayFast.packedGroup 6 0x18c4125802d0c6610e42044001832e454c000819b019e18cc3188143000e333481f84350b89001e0cb81450336000489c865f030a016c31786350262001c0ce8d4704fa336c65689c5001e052c35186a10ede1e0434c86af0e1d003e0009139000e04c40a18d4704fa336c14990f11a1e29d41f581450336197c06180c700b618cc317815f0cc2058c64090d1009633b40568037044a102c03786710efe1c741f685af0b7630aa003c13100020a4c0a183eb028a066c89c865f030a016c3198631017a1a143c086a10e3e43c40ce8d47000e052c00780f5196a32b481f83ee800f066c00091390cbe061402d80bd0d0a1e0438f8145052618cc3188239085640fc003800f01ea0fbe1f78cb6800f18c4319842b207e0a4c11c819b000244e432f818500b602f4343876f0d321a143c0871f0d061dfc33881450ad6329c67183ef025e11f4003456b8c6218cc81f815f0336000489c865f030a016c05e86870ede1a6434287810e3e1a0c3bf8671028a0a4c0b1869d0c8211f400383ef1a5a322486886d719ed001e06780cb00b60dac00383bf079201c2215c15f02860a4c0cd80012272197c0c28ce1196a34ac0b18c8721a21b5c67a423982be066c00091390cbe061466d8cad1a1e058c64090d10dae33b211ac68d017905160cb814483eb32ec26b8cb6828b050c0cd80012272197c0c2805b0c5e18d422d83eb033a04c46a3827d017a1a0c343877f0ede1ab434c814503ea32ec3878ce683eb051400091390286116c0cd819d0262351c13e83eb0cbe0614319863109ae07d481f8ce3218632da0fac1430336000489c865f030a33848618cb4828b066c00091390cbe050c1f5818500b6116c0988d4704fa02f434287810d8e18cc318815f028e051411c8d3a828b051c0af819b000244e432f829302860fac0c2805b08b606740988d4704fa02f4343876f0d321c4c34287810d8e18cc31884d7028a40fc6718cb702c2058c64f8c8921a207d41268234828b05140a381850c7218bc31a8cb50c8214042848519169d0fae06786330c62239436f8d3b08560faa11ccce7207e05840b18d41194632342bd81f5049a08e222dd0fb14e9050e0cd80012272197c0c2805b026215ac0a18cd5198a19d413e80bc828718cc0cb81430c6218d422d8b450c5e2d240988d470b562d1a22dc19d0ad604c40cd80012272197c0c2805b1a8e116c05e827d0d3603d4656445b8dba065c22d80f50b651b760cb819d0ad604c40a2869b0db9050e0a1819d0ad604c40cd80012272197c0c2805b0e221c5405e83a90c66178c31786310bda127c3868d468e2b06740cd80012272197c0c286850f021a840a580f519711c460a1819d0ad604c40cd80012272197c0c2805b0292116c05e869b800244e40c280cf018e016c31986311a8e09f46568d19090a135c3208d150d3610243af836b06e21c541d783cd1a21116e343876f0d321a0c3bf86ad033a061402d862f0c6a116c2d9870f834643b489845b3833a15ac00080cf0196031c31986311976135c65b84090b660dc46594143828e050c0cb81311a8e06741d48001227218cc2f1862f0c6217b424f86dd0e1b09f46568d19090a2fec2dd8c008dbb0674149800121e2057c2b5819b2272197c0c2805b017a1a0c343877f0ede19c434c845b02c61a7432084851a6632348688cf90daf089484d469d80b632c463b90d1195200dc112806e88b7061402d845b194e121409742358336000489c865f046a08e40e28cfb19f215ec8a846758ad604c4000819b019e032c06386330c62171420485b306e2332a333c46f09a5198666d81611935190602d812e8c0b030c14d45c5800244e40cd832118f633521f7c57b07dd16ce343876f0e260dac016805b079a453c1d8456b826210cc2188d4888b7065c67344358c5e18c42b543eba07e35021c5c48522150a4e00080cf0c5e18c42e5800885071a0c05e4131a16e0002006c65f198a071c0fb4001833a00040cd8185018e016c3188635194a32ac65d8087001a402c0988cad049600b40e58ca904320a0c65e827f052607dc06e80d5229a32ba149c0cf0196178c2f6854d0a9e32d41e383c107ae12620fcc62f0b9507de852820082630004067862f0c6226540008cab04f632ec805819b194a18cc3178631026232dc26b857b0c8104c6006819b194a021c0c280cf018e016c3198631207e10142048cb5081600ac00d836b06e2153c6598039079a0ec438787110e261dfc3c0876f0e1a1974343838b002202f422d80f301b603546488ca718ee05d4090400d818e18c431a81c1038e092c65640018256000403b800d0336033c317863121ce32fc14981f903ee066c65f8087030a033c317863102620b6c66f836119ba03743028cdd086a44ac5078cda8527030c10f821d19be450466e42038f061d9c2f041f9801a000409580cf0c5e18c431a90e706aa0b6409881f784fe1812098c05b030a335c36087450d3a44c203bd0e719cd0036000812b21ce3362000c19b030a033c063805b0c7218cc3188635033e036c09880011986342464a800d00ee0b644998d010506342c0fb8cfd049644fc89b802d18fe05fc675840902c6089468284d7137907de52a827d017a1a0c343877f0ede1ab434c8d0280ef003409880011a1232548828a550336330c06d8185019e016c31786312262) (ReplayFast.packedGroup 6 0x34000862f0c6a0d6c17c82d906ae0d7489c80930c66436422d90cf02ba08e41f7815f01de10e421a827d1a8d00360358093000218cc318863500ea00340ae802b081210a421c82790d35003603580750c6218cc81f800f00b617ac2f18cc3199a331c10e827700e6351c2b684330a9e0034400912a80eb003c00085ef0bc618bc31a835706b60d8417e82bd19a101ae21581f9000218bc31a835b05f244e403580751a4a09d40e040758c6618d422d808f0002057407790cf02be2054317835b05b20d5c1ae800f064218e486c8435030608cc117892d11b202a463c892680d707e4000862f0c6a0d6c176835700ce016c319845b011e433c0ae80ef04720da40d780d1085201ac05e808901160e2a035c0010c5e18d41ad82d900b61a0c343877f0ede19c434c812d000218bc31a835b05f20bb4007805b00d642a4657807521c108e63198635011e00040ae80ef0052433c0af862f06b60be416c835706ba44e4033805b21b20fbc21a80c50852022486980bd0d16329a0fcc5ef0bc608e42d682bd03f216de8968cef06c20bf22d6c0dd01b6003c87a8cbe8473000431985ef0bc618bc318863504720d5c1ad835d05b2116c04782bd219e057487382fd02be00a407783610496171421a4239800218cc318863508b6023c0ae802904961a7411c800f0642016c035862f0c6a1a846a3867d086610bc88785b70b5a16e453a821d146208c481d46a18d3a10a4472469d88b61a6e3198635011e00040ae80ef0052433c0af82bd00b618bc318835706b6439c125835d05b210d404480bd0d061a1c3bf876f0d5a1a640d1812d194d116e0078cd08473003c000805b0bde178c317863506ae0d6c1b082d905fa04ac15e909f199e330c045823908b602f2345c05b0d0e1dbc34c90e88d0b10e469e40738c6218cc81f800f0002016c3178439000e16ec015837120ee332c6638ccd1986331401c83cd01ba087403986710efe1aec842467d9a4634342bd8d2883f3000406d80dd0cfa07e21f7c6390c6618d41f74435995a449c66d43ef811e433c0ae801d01f2034407280eb03050fa61f486708717003c00086330c6218d46678d1514520572007c00f01ba349400780db07dd08160af81b6801f003c3198631040a34e481f8d3f085a3512102c435001f0814007869d0716351c00482790d421a6c02d806b0c6617ac2f1862f0c6218d45138a6314ba16d4118857b0b56296c81d903f0ad90e2e34e80010c5e18d41ad86a104ea1a2c16c80871a0e0be469e8cb90d0a351407a818d07151a2e34e86a104ea0004317863506b60b64043805b043a428c36087450d1602f40c78d448d431a740e0c0010c5e18d41ad82d906ae0d7402d86311a2e024487990af0496341c12681c1043a09dc86f469d840a349234dc21d22211a36101874a8ceb18cc31786311856308c2da8c1c84f309e46a345c594d209ec67f420588b6081221ac4311a89081610280010b8a081489c80870002016c31786350cea0d6c16c82f90d1a23946a384351a2d1a36043805b1a2e1a3421ac27d017a1a1c3b7869900b610d2346cd470d0b10ec69c4675840a0004317863506b60be416c90d92272003c1d480870c7218cc2f186310bda351428c849f1a2e32e433a80f5090a2fec119910a8b8b43642e246758c6618bc31a8b491686141459d4205840a116e21488e50dbe3512102d0d914de08146a38635000218bc1ab8361010e34bc68380010c5e18d41ad82d900b609fc05e82398d061a1c3bf876f0ce21af402d821f00de00140ff4205800218bc31a835b05b20d5c1b090d9001e021c0a0805b0c7218cc5378d2f1a0e339410f8239040a09ec22d809502c605fc4de4205840a02f2330c27b214508e631786310471197e04880d0880b024c2024641817a27fc09745c5828218bc31a8cf305f20d6a2ddc6330c6216ce0498408828718bc318863516ba16c431a814284f309e413f8cfe8b5f18bc3188635165a2ccc2da8b2a88b7322c89f8d1687db031414d414396a22d4a007cd45001e050c1f680db07de00221f6c00f0dbe021c0c783ed0286351c13e805b017a1a1c3b78699000218bc31a835b05b20be421ad1311971050e0a1842b81b6037469283efa1b233920a1c00f0dbe021c0c783ed1a8e09f402d80bd0d0e1dbc35e86310c66050c81f8d3904fa000402d862f0c6a341c0e3854f06b60b6410343ed8c6218cc0a1903f001e1b7c0c780870002178c31786350bda351c1f6913908b60d6c1ab8009086a0b6417c835d21b232b424f8cdb01ea1214893910b028e2cf42dd8b4087db10ac0078d47028610d41f6827f1a0d0fb63198631012618d4125802d080e102c123824d0bc640fc2f5856d0dbe063c043805b017a1a0c3bf867b07de322c20b80a907da15ac8508d070a9e34e22b5c6310b5616c45a8814713d510ae3188633028640fc00786df031e021c02d8d1b19fa09fc21a8d1f0d7a1a6413f80010c5e18d41ad82d92246283410f8cad2226343a1f6c6390c5e18dc3188635084e02a4215862f0c620fb221ac0dd01aa345c692913f191510ae0a38b5d16ae16a45b043ef806602721f6c9fb13ee16a44f843eb818a0a72149d1170d91003e0078d44847315342e341f981ba03546414145849e02d20a1c4d71a7d04c621c85ca801f18c426b8d3f087207e2003c6350122)) (q (ReplayFast.packedGroup 6 0x1262378c06122491bae03490708a170144285406f80b601ba038c05b00e107fe02f81fe813b021404e4237811208da0a5c08702950ec603083b08133021404c43af80c20eba1d9c0610765081e02f82068403017c100413380ba04ca097c05d025d1b7e3bb87688dbb1ddc3a646d78eee1cda36ac7770de11b463b786f88d231dbc34842838efe0a0a365c70b0e0d1b2638586ea8d8f1c2c36a46ab8e161aaa360c7490e811af63a487328d771d2439446a98e921aa235bc7630eb11ace3b1874e8d5f1d8c39346658f0a1992356c7850ea51a8e38487468d431d7c37d469f8ebe1aca32ec7810cb91a763c086b68bc31db42f0469b8ed61782332c7650bc1004633280108cbb197400842bd81b6016c15e466180be198234cc0f500ba439234ac197152d1a4e308906a8d170244827440181261002059c08d016502be04680ae8417019c10544038126100a203c093080d164e3188592841f019c107420d80ce0832108c0670421092e048824a84870244121424581220912344c0912005092604882488c8b18bc32244e38c66138a2cbc6310b2d139631984e489cf18cc27344e18c6613821e0c069078104e60328138827f019409f408180c60202056c08d015902ae04680aa81630234058413d80ca04f209dc0650275165631885948b3318c42cc45918c62164203ec06300f91a1e0478ffa82af023c0ab4155811e05520adc08f02b513a631984e8878701a41e143c580d20f121dfc069077d00361f2800c87df02441f7468586ee40a2341c0472025084e03382128d030004639467d800231c233dc00118dd19d60008c6a8cd3000463446638002319a2e2c00118c916e60008c628b6f000463045af8002317a2d6c00118b915ae0008c5a88b7000462b442b80023152214c00118a50f1e0008c5882bb05d40ae42bda23201ba13cc195048f019485e42058a6a00ba0fac59d0c7907063b186d0830b037488a415d81c6023405680ab200206e20a1c065032a04e2077c5a504d902e605c816302c237fa05cce2b02ca3a0204dc2370d8e1b2c3c087450db21a04147809906ba081203bc5a5083901d603483c68063086c10f8dc8801b17bc2f1800d057a16da006d0d9011618e431786310c6a00341ad90952132031c0678185033a01d489b913f215e0fbc0bf824d0032172c6a3807701de00c403cc06b19a100c60069095213218bc31a835b019e18c403a90af0b96031c1f78019011643640c2819d226e44fc126807701de351c3198031013501de00085c518ad00c63178635001a0d6c067863100ea172c6a380c707de006431c90d9227e05fc89b819d1266426484a80011a260f9c21580ef0b5e05740188cc3194a0b6c6644031828e00c203ac00d00ee01d403c89330c5e18d41ad819d0c6618c457e80b90086426484a8a5d193203bc60d81fd1a0d03be2f585e301de15b205cc00118ae319416d8c5e80f301dc668862f0c6a00341ad819d126618c40fa84d71a1234cc16d891a80eb01dc668862f0c6a00341ad893321b218e4319863102fe16e403a81c113c901d6317863506b6067431881f509ae3424699807505b6273a03bc00d0c5e18d41ad80cf0c62345c2bd869480eb01dc0b18c8c801b116c863800f01d20034048814307dd00c626b83e71a1234cc67c82171375003600785e30bde116c17e800d006201d2035c6330c5e18c403c806b0c5e18c40a380b880d718c431a806a817327dc2b589f280eb18e486c817f01d2431c3188a2b00ea02e43f74079984e19d42d88c1a80eb43646688a6f0c7205fc074819d218e022c3198631145602e44f287ed09ae34246738d19191a09ec06b90d2801b431c006403199a24364007845b218e00c431c817f01d218cc03a84d7048e1f9a03ac0c90c5e18c42e5807480634364672800f0bc617bc22d82fd033a431c0188078813719d42d5827880f3116c863800f01d218e486c817f0c6618dc31a8d17145602e44ea82310b5a271a018c0e901a210a404584d707ce342468c8c8d00be09ec06b809b006201e22dcc0011a26000462d8cd10c7218cc318817f18a6058c4f2445b88b618d4317836106ae030c06580c721b2452c679808b0b7244dc89f90af07de093400c80790b8b000462c8c5b1a26317462980f5007a058c06b8099029619ec3bf869e8b7318d4317836106ae030c0078297019642ac31b85ad83f209c222dd14b197110d616d821b143910ae31c86370845102600886690d8101d603a8d1887df18c431a824a87b3017402f8caa87170004689432180c6011c03e42798b523082123ca2b017108e604886370c6218d43908246817b1a2405e42338086018c860422f808e40720fcc0472085070684580b882bb18bc0ae8b130b6a16a458b415d8c6618c457d8b0907ce2baa0a1c01900f104b6858809c81df0f6403e40758af63522035c14316b1003e0008c6c801b010c860400180d60004317863506b60bb41ab913908b6003c1b490e321b6003405a908f0cc50036035800f000218d4317835b05f2003465781911a4d003e22d80010c5e18d41ad82d906ae0d7486c800e80d701ac22d40738ebe1a4a035c001057a18bc31a835706b6439c1ae82d9001f18cc31a808f0002057407790cf02be0af4006800f224e0644673400f994e062c65d400d80d610ac006800f0d0a0022007c06b0856) (ReplayFast.packedGroup 6 0x1efa260c4c118f132ae012820a99530a6c1b44ca7897e31e2652c6170931328e7098e0505b6383a34dc69b0d7a117264fc6bd0d35327627e842299371b2c0a38332993339ec73481631bf51f562758c808cf319e43ed864f0fa93256261847299270a8416047c5811a023c3e24c8d89e612dc5314c879cee058c6fb4c818126023c2724b43818e43223e2c4f7036605fa33cc67906461c240d987bb8f8a19543ea479587ce136233cc0250416008c19182b90eca03240138015023e2d0c64087910cf21e7c6468023002a0c8c08f80bf20360bfc063879b0f461e5c3df81470f7632646498c950f2a13140dc8c8699331e5c0478eaf03fa15bc3e44c95817e005480d82ff011e324c3ca8eef09023bc23cac2190f29324e046808f1a9a059c1b18d7e8cf312ec2238a630c2229bc24d86390cf132063c88b43191a0c8c17f879f19021e8a646c093011e13b46464b4386461ed45a1879e8f6b1e443cd810d0f692d0e3da87910f460c8c17f8b4319030a943cd87bf0582051c8834b438646024c04784e509d61f1415282ff0f360b0437486bd168632043dd4c9187ce160a647c45f05821cd636487348e1302340118015011e1c240bd4c8d8892139a645c2311dd522662228ffc8ecb031c3b2487b90f6192c44c4c898aae17da643c08d011e3b6473381671c1d321611883370afe1c0e35b8702990702fc14d4c818126023c63fc44f09d121e6328864f10f131f637f86ee98f71a0c1b44c798c2218b263bc16702c2386a63ac1651c5d31ce7518efd02ca394a638c1d10419075e0eb81d90bed1d9e1b7876698df03d402e4c6d89de2cca288c5111bd931ae0cd833d02a931a60758c67832e0342632c43b0789318e12e8c618396090a62fc19706a531760cb836506a5316662c8c5d0c9219345c84c5d98a2195c5ca4c5b8c8e260262cc64f0c8e194c5c94c5380ca314a62bc32b032e06f425f81b718ab13dc28a4c5380d21272172c43b0c890b7616e85d905c915a61bd86450ad20f02613c051024919062ce859280bb01743204293852644a2611c1c7225130862988c1b8c3a17da600c2950b4a028c1374b778a9616842d180b2965710dc5954b5d83360cf41a94b578c260c7c3164b5384d22d4607280ae969305dc31e4b4589fa02a40c14b438882128c22f4b4189e611ca599c44f09c504a607c8154824704a400b8122965b11242394b2b86ee0f02443c04f082e0dc41d3487f8be6152a0b4c169110e192443f4b1b89da112423a4b1385520cfa584c44908f12bf60f682d495f70aa416a4aeb874211e254bc61f093d29d61cd8a6f888e11da534c39b08f5298e223847494bb0a9c1694a5b8742152a52ad05f213928a62d58580943b14a42c84a0d89de0fe4270487d810e022c4fb844310e71cf4397845e90c714b4295802e909b1124270416982d2283443f416982d21cfc35b86af011602142d3886310fa21cc208884c90e7287443988838c5e21ae27a81f490c7022c04485808d5706c40d580d08b13046c16a4169943a21cc514808b010a0224431886b02d2213435584e509c2179c32285a70b1221f442cc5810f171d6c35dc6bb082116260cd8a1d10e61e2c04580850112170481b85891c8627cc28c46ab90fe18bc35588830b0e19123f5c10d02d51aae43f89ff141905a643f8a0d02d21aac27041698bce19140b486ab87f20fcc2e44169943a21cc2f386450b4e10fc52a8859010e022c042808909ca296c43e85810eae1d7428c85150e5e1aac0cf84a108ba0e0c20f817102d21faa52dc62f03e9295643f8883089213843178645146310e42e485878b0e18f2431ca1d10e628a4043808b13ee137442c844510c628ae25b85149453021c04584eb09e621ac4fb8858944f0a8c19b4a1d8caa21fa507c7750ead283632288838c1a193c44149ff887217224fbc44309b927ce04680e301a127c615c89eb802e07ca4f2c4fd209a0344046817e8d1b1a342a949d5809e02b21f4c52f0b210ec627b8182807300e41e683b107d201c24e7c9cf1f6e0f447d749cf879a0f3c7d949c7808602b24e2c19901fe05524dec105055205524ddc0e9132b0124808492d833204e2472c44f09d61382407c0f9032605bc0aa480185560b4211bc27b038e08da388c59b0e211fbe0aa90cd020e13823f6c04707c201f2102c53704091f9e7f784311fc51e1627c863c8f0713ec31e47818c321912179c2eb05e61dfe1bd83790bed1dde1ba83a68edf065c5bb476d8dbe1cf426c429781d60d9414b476b8a0206923b4c2a7059d1d9e1ea83c08ecb008c09c47638052047a3afc59d0b2d1d662e086448ea7157c1e0474f86ca446a3a6c34301a11d26090812901f60b3a3a3c52f0b2d1d1625c844720d91d0602a83a68e6f0b6c34c42fb85f60bdc2fb47118a52165a04cc099021e1a4433f46618e221982399c53d0bed1ca6019806e8e4f0a8c19847218c560caa38fc5a12041026e06e827501120944019809a8e3b0da41a9471588760dbc1e047138cca1b82388c6bf0d420c5233cc3d50df108de04c90ff046d19ae33c866b05230a4432b828e86eb0dd41b985f68e1f01bc85a86988e1b185c322470b8dda1b82384c12509f605fa383c5450c791bee221838708b9173e07b85ce83ef18ac2bb415d80960572096c0850259017e02f81f68df301a48184497892e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c21583c90816027474e8cfb0c7a11ac812409d81aa00cc0338e9300b2087404e85471d19215e0348ea700d2018c334805d0792215a430c06900ca17c42f2849e90af11bc688484580ba21142378ea0908b018c2e2805d07923a84010801319fe0e9a3ffc6250c8e193c19988928a2317d42f4849e88ff0f347e1405d80ba336462980691a46336c682847f0a223f941e4806900ca21141e88fdb1d9e11c4240885688ff336c62983c900c61ffc42283cf08fe0f2c42b84711bbd1ffe629806700ca21841e68fdd1f163b4c2a384851eae08643ff4d05819603040bb81b899b7007400984f709e6048202eccd91a0a01744308c530792145466d428380d2018c6f0405d98a601a4032805d1a0e0a0c7678fb5090234a2141c0691fc90176629806700ca0f3c7c58ed31a563eea001c0dd043a09dc141805d0ce2000c0374d2b890a34a610e87fe9a4f19ec31e4d2380d2346475383cf1d5534660318d669a0b3364629806900ca018c6848d191baa35dc6828dda9a33314c03480651a323f2476184810f6d34666298065079e3b1c689c4850f6d34261b08d1890c3018c6f5451198a601a403280631b1e378c2888d790902218266cc3c91d5a32e46848cd91a260f341e78d271a463f82693cd0919b2344c1e783cd00023f74692c5430c7933e667c8f5299b3342466c4d238042004c23886d989ea0e9a33fc0631bb104b634e86d8813b09dc0e18255025a02741d5867f22420802690c21500bd347e0c481a699b3336466b4d1b99f618f267fc46f19fd342668480631bd93466060829c99ff150c67f4145828a16da68bc00d0ce934566f3840d1ab1342668483cd1a2701a47f34d099d5a00041e4802100263f7c2378d089a2300840098d089a1f0484686c5a12009342e1e485769a130e9c2d08cfe9a0f01a40338f849a0b120c3db4d038a1e32e2680c5f10bca126a67fc01d002640140904cfd8aee149c2a54cfb8182168c14d4cf984321e4a67bc7d70c8e1f7267ac4f914c533ce7e38cf1879a3f02677ccef1dbe05947144cef82ce058470b4aeb888e13e45754ced8b4a02a42134c6f831a31ba675cceb1abe352c0b18d5c99d733ac6a781651afd33ae0b381611a99339e277863c99cb168c81b4ce38b4618f2670c4831d6900e61b6803890933cc41118f68908b212425184af1089212642484a510c1337e38982be99bb085410c8dcc99b71f043d584a90f6d332e3c98ccb0f393366034806500c637c46be84831bc9335e0328069093a1eda669c6130c593346278815302f9332e0fe87c6999313c431e4cc78f8e1eac1d687b69983087410c8f42997f08743c94cbd8b4607b465dc87f059d32e63e886550f8132de1f0808080bf09dc02f4cb589e2060a659c1c304fe08024edc4fb08e5010e02189da87bb01241ee4cb180360084013802d1fee11da657d02b0781326e21d83c09803159c8434b8b882e2e1e1b8840096f307541054133831a03d40994b1f86fe17da587c0c1017e0dc4029802e93b7038403e483d874a01442a5482d897a145239fc1b50a311ade0bf83b101f241d22ecc4390b160dfc20145d78d5620ba2eac6b70e7d0cce2fe85ff0c0217642eb85d50ca2193c3298c010eba1b2c64d8b79105a20f41a4834515fe2b742758b3302820cca41ecb7b15c213ac599834d02820ccc58f482d8e1a20b441e8b87107e2b842e185bd06a20d340688b8b163e0cc419982310282051c54189db013e13dc355817e905b1c341a4834b068a2c2c416882b15ba170c2de83310666034458782310282051c0da8a7d13a2027c8284c019802326e581834916fd30066008b7995ee0d245bc4c018e1a32bc658834906962c2c416882b0b86034460081b5105e2742600c349068a2b746008c9b0e8532c6657870d0b4e20f45c3883f15c2170c2de8351069a03445c58b1f0afa15fc1f383e504622db454184f5014616942114caf8e1a169c6588349170e2dec2de88e5195e2e2a658c70d0b4e2c2c57f85bd11ca2c3c657c3e50af930062d3834906960d14585882d10562b742e185bd01a2051c5878c850afe3ff453e822d18022bb2656c6c90efa1892655c0650276008c0684ca380ce083401280d091af235c04b889e991f18d431e4c818c2a19125a1c4471113187c2fb4885808a4222440c5d70bb2323a417c4f70a3120a622784e11656127a32fc1970cbd209631786310b8e351a405c17f02fa012c057480987f210923f6c61f09291f26156811505a91eee2d485210af91ebe1c7839f005d1e8e02780b28e8f024c04887468f3f1e5c3cf87c90f460a9433c871f0f762024012820b1686032405f8093011a009c01180910c1207f438885a30f321ebc13882b90c5a151c3f685750a7a0f042fb843f101616a4290868c9017208442583031b563dcc1e68f748f5f1eec06387ae8f9f16a43e74809905a202444081fd011a02442d1879904de09c4412828103ba0c0c86a90828f770094105871f0cf2032404980910e221e642e487bb105a2024440889111120c2c0fe87bf9ec63ddc2bd8f7c8f770094105864f110a20bc405888d105207f42d483031ef91e6604680910b4607b413847658af63dc238fc7a30f3e1eec3cc87c50f2219e465587650f7e051c38f47af8c1a0d6a38fc08f011a328c04b87af0126023438f47bf990213ac3df4c819902) (ReplayFast.packedGroup 6 0x117a569c3830a9528862848a20943b28745f64a21875a3faa50ec5b117cd0c0650e830d0602288a50eca3706062b82507c5ab0b6a2ef24e3c5ab0b6a30ba496c5ab0b6a2fa245dc10d11690ade01782b71127114c2fb47eb821a228239cc7390fd5219e14a82728eaf16a45f54551875a15422c1c6df0eae160a42bc8670cae196442b486790ce192c3248b7e90cf2e4c32a8b828ce319c45e04865860a324a430c3a310bf07bc2a548598c9e2b52427c84f0c92193c56b4857987a19345bf4855821a22aa428c305062222ea427cad50c8e2b4a424c4af0962128c5d3483b895e128c4aa4833941e160a35bc4f70d6d15a624685689037039c04042638b3e098a404c21f19811dbe27788088de3038c3b7427d84fa1bc2174c4f31929074e0e982e8902713f467647fd832a04ea2a7c0ff1259001e04386310c66022c667903f199a022466291391986001c66a85eb0bc6153a3e6c6330c6a026e0cd90cc80c7018c0348669013619f23c5c59b14391d762ad825e8d17163434546d39f3e3e741e68dbe8d8f1014201844906e211e235dc15309c617d419f45dd810e0224513425984b21f4a2a7c54f0ada05a212cc2590b361f322e8c4c30a2916060d9882e84b3177412c808b011217442c08a290f76169c0b48c810b46206a2e8c5dd011602143c54259811602140448859010a022435d85d104b11aee04580850d761b4a2eec08701160214044859b0b461684427885110261b1c2c08a290b0617742e882590d9a1bf419b8657106620ea363c08501121d74363825905121ff2419c833068a2152422c60d0fff131431647e78caa208a3e0c4b908e50ba6174820e8f6f072410740b7816e01ba3c9c5f505f91e261b18c568f0f185c22784948ef701440934283850631d4772471989e611d236cc0eb0a351a8e30f861d078519fe3388bbf0b522f12338c5b10b562eea070c0e1138d196e22484e28b7717dc1ba850d8a6600ba285c55f19350276424821d0139141e0738cb688bb036c037441786ae1e041a9440b81fe2a9a1d9c59d0a6a0fdc2c8438b806a03740374263847e09b212fc5e50bd617c40aec1d5041901960748cb680030194000825f02ba098c1e78ed286db13f40c1425f84be00064228000865f110c22e42938386348212fc3c91972057412f83cf079a3f7402c80010a3a0a4c8078fba8527019c65f8f8a8507059c0b08e1c84bf097c0ae848319ad097e0ae806318a6344c6f8400180c600046ec4235882a18f20d2c46b1a490006000806d0f2500060348067000233cc7bc8a210a8e3d32000c671192e057400080651d8a03c47e88191090a04ba0aec0691f8e0a0c0ae8069201e019c7c28cbf1f6905760ae80691e4105760ae823505060004034806700ca3e147678fb5034a061211ac0691a123f1a0d2c18901b619dc34f8d0303490576141800101b6032c060806900ce0074009815f02ce05847c28e591e0202ac0aa824d065e0574868825f1ea63e7c51081c304f60a4a0aec01d01960554197806900ce3e147da815d030a19c432d8c6b18463e7a0aec069003a09dc13d8c6b1f25027610c8f4480bb13ec53140598042004c27986d8800717c423c40018002018c6ec800100d2018c6f080011a32017431583c900d2019400184d109a6119c24f861b0c2e016403380631b6637bc2a787c680b303342e640038002027466c806900c6000c1c5840b1bc2018c6ef836d013610c428780cd0196018c02c8d1904c636440c8848502ba35648078dcb046a1c6435183b30a1a15342a7863f0b9a37ba11ac08504ee036411a440b800219fa1c5c0010716067c28c438b803a004c27984f702423462131c06500c635ea04dc0cd019601a40328063004200742f685e30c66116c2dd9077093e12141c5885e80bf18ec28c40038002019c0318db2800301a4033840b1f0a000c205800100ba01a47e38ea719f2007400982cd024a11b431e401f8c36127a001c40b00d2007c02f809b0006071c0e18f9f04c63d4a04dc0691d4d017e04e806919e5000e02e840b19b20f24066806900ca00843158cfb1d9e3ed4001819101ba087404d87890a9a017c2d0859b085a100c3f340038c7601a403280591d9e3ed428c819109a613443c387c108ce11f40018507093e185c3ee409b819a032c06080690042004c00f85a10b36168c20185c9048a02bc7f18fe91f3e026c72c426384c6142a04dc57b0135102e04e806919e602741e68ea5013a0f341e48cd900ba215c24287b70002102c250806900ca186c24f84670c56105c3eb86bd0ef61ffa42bc0651d82211631587b18fae118632787d0882f128400e8013024a133c3d882c910c2186c230843f0bed102e3158d0a813b0174422862b07920084009809d074e11bc66c885700ca102c730848510ce193c432440b80260f24010809d00ba211431583a708ca01a4032849f0c3e0ca4034806500ba0f240108013013a0e9c232849f0bd211bc2a382d4813b211402e83c900d2019404e846f0c56133c20585ed0bc6127a205c05d19fe02760318d6719b2215c4498d05090a064427a843100ce341c04e8e01082e3a4c74e8cdb1d51027620584f51a0a0644683809d1d39341e031842b1a3534160328e609127018c2158cd910ae211402e80651a3239840c888931c02106420d863c99b7022c02c80029127)) (q (ReplayFast.packedGroup 6 0xb5c16a82a7065530863e482d5055600ba5b0c223042a36aa56dd09b12992b4630f8453056617da566c0a9193926167ce89910a12261241dc83b1d812b0e4cd8501131d2af67b288091b852aee15c85f6956f014c1d38125054e0dd23d5c9050f562532557c313117128664a6891f060e23423b0c137152d03ee07d80fd0bed1d36186894e8d7713c427045d385460a8456d434f8202126a180c45709c508de3238b60804308fc35d90ab0a52167c11f85930b2e10e46a0840106fa0dc4610854b03da0774010802d0e9a024c2d3815f0c6215e485a85bd069e428c10580d3013e09bc14080eb0c7a13ec5bf8575155e18ac2e98655049a1d841808e511ef23e647e0803f046d1d860f68ab71fea2b4485b8ab08ba70a7c50c8abb0ba61d84833833b1a112aee5818a65176a30bc5e58be306023362557c5e903da363a50cca19159a2aec5618aaf217a2af285bc307216d42f60fe83871f0142de0fe8f78a16b42ac3a68856984318c4157834d18421732851c6430bed0d3e1a780d08e9b167c851874d047e167c05484fd04e2151c21350a389e2323a3a6c23f0a52167c2cb85930872024c2008021047e167c851874ca163193c7fc50ab8b3e42a631890a589ee18f2851c09f052a09ba850c98112c612944c7509f927e24ec2528940a13724fc253894092eb25d42538982a1331154201508f8c9226e2326d08f0cae19344db508f929619244a7508b92f6129c4c45071a0e225ea82bd05712fd42162598972a0e32624252895ca0db257c835c64912c5417e5d286491751415e4b084a51319414e7f5894ca0a30c0c468504f9bca410e27b9052a0770ccc31245fb8bf617fc60850318bf6180458b41ab835620ba814c36f0785409e32789aea04b193c32389b6a043110c2208bfc94a711045294a838ca6193c541501d8c9e194c4a550138c9e2fb2808c64f15213c060a98f00a017195c4af45518b5215427f7cfef1859400e62a8de48f1313dc25f8ca70a2e06c43c44ffb937219244da4fef8c9230a27f5c65713692f76221844517b93f9e27d84748bab17547fe45318c3617dc286c5310a193f8e1c884789fc30d144dc4fc38cb22a127dbc7710c49337e150830519bd3da6195902c9d5f1cd42314de59d5e3da46f28eaf868a36fa6f2c6550c9626da6dfcde51b7d271e4e38eaf18793ece150860b0dbd3ebe0a0817c94c712ec5314f9f89f635227cec5030a0a260a550c5b515413e4e07381829efb148430485a90aa707f42a94f778baa15f27bac02d08b13dce1db85c89ee318346c74f69934219244d24c199832192460a4f6386560b42798c3871fb93c060be817f1dfb012c0924ef18cae2682760cec112a53b0e76189589ddf169c67c4eeb88a2401a772c10302793b7e2288cce9d8f11442fb4ec3894a2612760c4a912e53aee08b81f105a9342e15081df1a151a6e29083870d353ad6746804f03013abe2d48c329d5b0e1c8244ea78ca238a2398cde713451abe1a28b7e881f103c35787309d3b0d245bf4e8d82fa060407180ae9d03110c7fe4e7b803200b41d34c1b8a4e306a734c3930a95398625884b312b12f661448256976f0a8430082de97330c3c18888bc895f268c4b084af12fd1eae18688d0884702340498422800300043d548499732212470d897e97332e647308bb697332f645f284ad1731398625384b3173d394e4b1864712c12ede5db84a5180938be2028e2b887233e2714c64f159d387629085a90afd386e25584b512a9385e2238cce9c0b256425689849bff023c04681809bf714b40ed4df7837a05fa6f3c6551369379632c8655129537264c483e712cd36fe4d086571289363e192862c9af3193c4d04d7787420dc42014d5f860a245a65bc6490c9632da6aec6491a9f192c4d04d4d8a5a149c6574d4b82823ff26a4c447097611ca6a2c43b077d35062d08d069a7f073c0f945bb8c2a16ea69ecebb090a3d4a69dc371080d34e636b873c9a6f3f7c7f383cd1bd934ce51c865914cd34b6015801b023d14ce29985f69a5714242818c049a53091419f4d23843a3762690c10b19250a4e30d85f681bf037c1494d1b89da112402a805108f1346631a82af0c2617da689c4431a2311045ff4d0b86060afa684c17b02160b0a683c6352009341630885f69a0704e424f4665854218243324cff8a4216d42a84cfb8c3a0bf20b6c09502d90ee630d83b9092933e6306864499e7013405946bb89e21aea58fc37d163d104e04b841299db10fc22f4cdb809a02b2385c2df0e16324a66cc1fd070e3dca66bd06710c933561bb843708051ce639c89f690fb043443e4ccf8c5e185c2fb4bbf818a2efa666c61b0ad9331606783589987415c19b4cc1947e19645194cbf997e19543278be4997f2f8c3288bf297ef2fdc324864717e52fde5fa864f17ed326e64a8c9b0c9232de3238c3a9937325461e864f187d325632586550ca2314261cc64918712e56325865518992dfe5bf86570ca62e0632c8c3a96ff2e04328864f16fd2e065c8865517012e0e5ca86510ca6191c5c14b95972a193432c8c3e972b2e543258b8098eb00a41254c6b819e2efa62bc02b00360492629c451005d308e30a85270ad92fae30a856c97cf051c4fb4bbf849600b42d94bbb896212cc5da4b938be2179424a4ad7833203fc0ab45df8ee6419c39682c10bbe) (ReplayFast.packedGroup 6 0x13cc31e40b9903e1f8440e882107ce02e2141c2831c0520168ce88048173024c046808f017239bc77081671c3139be049808d011e02e47374e7789f20e8487c4e6589ee40da534c39b0f811ea627984c314d10c3e3cd830f0f5138862618718907f194c327883e9c3f17243224dfd87ce3ddc26c4b8f84a6094474447478b3e1d1a366c25704622e3c3664db98a4211143324da5811a02442d1826e990f321c73247e99c3e3b5c0b28e768fc71f8c32c87e89aaf05947104cef99de37f26aac12b05c135466aa8da51aa2093c6ab4da584a2094c6cb4d95818e1c7c1a94b1389d6139a448cda70af636e2420c8410cae22423fdc091011e2c4a3fcc8050ff208c43fd4d559aaa365412a8dba9ab7356c6e882551b494686016802b0571000e27c83a1000628aa299c62f0c2a14ca8cfc45509c1467604880930e21217e2d183a510bd098e11f8263233709c48ccc0e50159465e29681e714554656328864f1605464e0fc8368a32319544d1518f88721732190c0e706414636478918b9222043444f51898ca22322371c6e30ddd461e3378750a30b3acc4ce4cb39206192448342918c9e240a13fc27f052232ca8c1c4b113412b0e47d88a7021a25ca4c2c985158626928c0c2a304620cda865c4f903e9154e3048552a147432c851517f8ada2de417a85f6a2fb13a44e2849ea2f718542de8644a2f3367c1e78f52a2ef012c059517585da2de27cec2ab059d3d6e07381b89d6726842b7864f13452e1627c83a108e52c767ce802e95032a045c282311639063e0c68187031e3aca147c63704da05120f0c18d030e35ba0e2cf5308663d6a096c0dd04ea071401b824f04460a3c09681e0a2e718ec0bf51718c664486276863ca23313ac27b81569dbb18ec1374edb991a13cc25b805308e539ce15283308f2b11143ca4e1380a6047a36dce731c26059476d429184aa036489086db05213a1607c80fd09c539e627d84788f83111c3e04e7382ce384a707c16702c2383a736c6091ccf07f488c4e2789f211ea70ace1502ca05847134e159c2a059c76e4dfd9cda37f26fcce671bf1380e7018e7302c63a12736ce7f02c639b2733ce6702c639e2709ce2502c2384a8b7c64f144545b63278a2ca2d70b341b4406f806e01ba8b4c9eb023d459e32789caa2cb03d40975161a2c222d28b1c0fb023d458632488b0a2bf13540ab515d83ae090a555c6470c9e2aaa037c22300dd456e4b091598c9e257a8abc48312a9454e04b88ec95572aac04b8bd6a2a301541ca802ea29b00b4015914ca29f22cc32788b0a29b0ae41ba50e383a2082a07fc0ff21c5452e022903ca29301140924437886e0ddc03a5143854e0c7402882d0929f253c4d281a111691d763ae90870a9507de1ed81f6a247166c891514189d6138a89fc0f7027944de0ce813ea2630434649512d82364192878c5f521e107d631881f4a25713e42135129863a4192893c31d0ed1339e3198ce6a24b064c0aa50d7832e435a77cc1d5041d1fe6048808d04d61fe20ecd0ad048607642c84ef78b1e172a758cef71d62121477c51238a52164a32dc4ed0cb51c6e396871aa23b051c8975119854a0b7a88bc5f708ce0b52596c7730e5a411a52dc5a30006152a430c5a510c128ae2d08a5a8edf16743b746f186c61bc235fc4eb166505462788150884313b4596441f89e628aa100c4210c76107a002c6bf0cee01bc0028200a22b13ac28c511380a641140905111821a4272887c053074d441e15682d0a20b06d4880c34b01a143fe125827090cf027c43350fb8b261a242b64df7811e02346fb50f9811a024c212441d9656107287bc135093143d609a82fc9f3b363c7ce50f38bce17a408450f18bd21262876c1b3076134261d28d08a17b064c83a4ec7830605fc07c8c269a57014c0924bff9a562ffc60b4b9988a20e02557c61f1d8d1eae3d590bd17322aba875c8d30c962322867d0890cf536660f88d989f2f0c2c4854f41832e0d6212bc23104ad02d62dc80b508513cf61d084269c9f0e5422584789127186c4494e419f223cf412a8e409bef02fc0638df69c8f024c86743018c660c0271dce3b1f2e393c1298f489c7738ec12782551c8d38ee71d82511e810c066c78888828b16e40a285ac82a305441804889889e2222874c63d223a05fa872c231066101260249088a1c7066409d40b5a15e02d412885b6a1c3072c12450c78c8e431a86fc2a905a143560cd907493d700a44f550d382fe20540c150cf86e200ba863d0c7120d357e6af88fca193101c29583710a95431e18888d2828b18c48568144a1871bac24d437d86fa1002860c2fd033a04ea775cfb51f3a3baa7bdcddb1f5608747bd50bd973223ca85bc4d30cf505360a6817d032a0422637c48518dd3ed615388889a23372c7d883cd1f692f8622b84f10d76138c201815120552f765ee8d1117c142d60a784e29b33401c6e18d989c3718746c785f69b3304441684b8f8d5a15fa591c36f1b852af65918231171d202655e8d9910123cba702ce1b1c09428e0ef8228a1370bf4081c1030bed3fd606183569f3b187c4494f65822200ba54ac32f15293b0619582ce9b870aac156802e9a130e546844d8f8562363a6d5c0cf07811246248848b0bed2d8622786ba957b2d8455e4d8f856600ba6a0c95309622562684c11b18412ffe2828bfe99b3))) (q (q (ReplayFast.packedGroup 6 0x226a1c5c18901e200ec0b380d7021e42cc34886b122a9066686f838b05a20ab43478233033108be65a817a83330e2c16882ad05ae437c347822f03311a3e0bd818309e243520ccd0df20ca0b5c8488f791d42376401a815f057634bc38e8c5f1f520614339868f021e03c40798ec51df606641a9422f9a5e1c7462f822f06d1317e0268265015e1684802471da1be030c07280e320ca1c721face7722ca032c27783f51b850e2e83290df18be08be16882ad20ca06a409c8ec505ae0e2c1178dd887173a8407882d720ca057c15d8035021e01cc33b8365071532d665a80ba87173ea41c58c49843a42447bc476f9c0a258238dcc490edd15f622281470af90f4e25290490e360f4a902c0c5019e06da901c23d03b548068e2856ca3ff2e142f88a2aa1370e642bb47358e6a417263ecca118fa426a56bc15b219a2b5c083802b019e0f0424f51fd8caa479a8fdc3250d2547e630b836f05ca0f028fbc5bd07d147d621c8400a3e717cc2f88a59826a04220c6c6b114b20632394c0d50e5147c62238b40a3df195c5af51ed92fe22cc0868904a3d717cc8ed51e985d6126a8f3c94b119e0c3448149d79672275c0868ab28bb3176427051e58e6a0b0a8f1c5e90bde17d485a51e18ca2193c601519f820204f275bceb709cd4596082815aa1b719545ea4c2d97fe30b21fac3f5233d426e1838e6c851f18d414741a38312068a82bc4eb0a292f860148be09f5f13cc7d74fe38b4a339a77bc4f91fc502d686d80b49db710e477b4a75897229d239fc4f50e7d2136276884c980f05d46034c6f888e3b6a05dc19901752ade8228ab68b7718bc2dd4431886231ba828c2b321352f8600b8be0828b18d40a248898c662222187c30f0fb5381e70390569a9b0c148284bb78a5635325d7c305176d2eae1b7837908f12e765ce8baf0a0a2eaa842c0e313a9418602890609fb7047c0918053084106360c691648f27179c3c94e619fb639841e783cb1bbd3f6e7f28fdb07a237827b9c4f3098a1452683c5a51a0d0ee630b83b91ee612523e0c4fb0f81082610481da9f5f131423a4f9b89ea40da761c10b1f5d39562938a2a98a3111c24a46fb89661bea627cf9b1caa09447d64c49989231142da8c4a989316ac2d88c428edf312462885a9189d0ae608082b887f30fe427084570242014c025876e9c1317342c84e079c0e12b48424e0792a6129c4aa483b90763b0c4bb425584aa381c70451df8a4e0a4a8eec05308de411409251db82ba0bf28ecc31f0ed1475e19191a3859e17a431645d58b3617d4225844d200e468c23482d48afb0f9c2ea857ca3ab051c6504eeb854e3baa8e9c59b234547462b89086a39f089c6d951cd854a080a506c44f141929e63238a78a397188c64d4d4f9a9e26da8e4d00b12750af60c482bca38f15841084ebf8c2a170c3224b2380d22c8a75bc4e102b5095604a8e071d6e095475f4d9b812a0944720403f921a0c1c49d403d806600f401f8d9aa38b1dfc1df51c3803200a40904fb9881a3ee28e0c8ad12f2043447f518781c602c2733c42709de16cc1004e1d80a201340c04c5384623872381c0fd18a5154e73391870aa515fe2bf8703066146de43181ed23693c4e07c8156980f038c4b8c04b01591e5678989b90f2a13cc25d8c070caa30423cac4f912e213cc3ca8c9b098e258a3cac9b309da13cc8db87949c7b025c11881fd1c7934e63bf83c28f2b128423e899b130a26b422287951a72121a8dbc4f30ade326a789c62309e6326a786c1ed1e1718ec8db887f90fe0b525c5c59704e210e45c54c3f97fe30fa6c5c02d0485361e6c38f0b1b1608647894f0b844608546c44d879e1a361c10e8f0a847f167c11f8270a233446481b437f86fe101a8dfcdc305a9450e8a19126a37b449c8168ff4a37716941394f959f2a09441298f469f2b3cfc12a8f94a16342c44d1897f094626328dcc447170946de1ca83a508e23082713c2ad02222bf21cbc3971c4d46d62d1854aa367167c2c84e73846239ca776c4d108e93ba60f5811d05a92b362d28acc8d9b16a429086cc9b03360477682191dd14016072804d015e401486851b18402169481f84ef084d46be2e385cd0872165a8d6c36f077d46ae2af8c64a3530a9c18f82d0a34f438c8488270a34b006c8444047808e42228d1c5290a953f0e1b78fc2a1f300dc38750bb86920a7285ac1d7049501be06e806ea12f159c106425d84ba0a6a103c77f078104ce10390bb0265040e080810287bf0f7c0244a5594aa425a644c55d191140ce2b885a319f93f0e1ea850a813f027c0c14e619fba0f346f544af895e35066a08e61096a25da7bbc2cf20ca01440904c999f862a7236dc6db19313aa624684890bed382e477864711d9068e06d81a29c0f381c129824f1c15381e70382511d7121ce439898091c304dc46ac61f09312276470889d021a23524e4c4f121691dae754840d1c011a9671d82831391052e00d83c0824f014c093412f831a40cc352869f025e1dac0a54ee19172230c086889a9177066c19f48739176241a26cc44310e6136276bc8c9117a068444d4e77820a0552737c9630c962562721c303117d386607480809c23331c6774e03888e0a4a66fc60119bd20d608d84fb1bfd208622084a708bd207e2d08e76903b08c4049808d0122023c04b8e431c220f9c0a388348fc3) (ReplayFast.packedGroup 6 0x187c87b525588ca17da929ccdb04dd4946803852b1dd5136628484d8a49f25e42538986a49b13ac31e524b802e02ba924c447093d053e0d484f1029e202a4e4c44f139107660ec8594a48f112427684e79d6e03e4273523da47a0bf2922cff70bed27165b089c518fd490e2fb863908e9490631984490bed48fe68b80b49d671944759523d854e0bbc09d80f705a148de08e9236a47703e40ad45fb866617ea91cc651185d279e32889e689572684255898a98bf3ddc8e1813518bd48de08a802ea46b03dc17e5233a0a243028f2c441021a479422f52319b1e17da149c703052547c622885309ec703e40904b9f88863abc84e4b33896e47c224bcb33089e125c5b04503973a140c2848b9e8e33046c7b18718892f134c2a7849d092e0ef4595522f815213f40bf520f8b7e03421f4d20f07d148b615282311985075e0eb82488df31dfc37c522b861a23d22c1c2310b05330e1f38445028e330c26e5229995a0b12913c90d061622fa912c4470a61488e2fa8b409fb73a147ed4417832e105a910d2050b91377e5208655147d345668a8ddea43f39447e6840d1f8148761a48d95220132e665c8180a43741d40bf5219853a09aa90bc19d093d3d8e08d8f62a40317c42fa92009ec717d47b15211a422228a90ad1c305a92c7607280b08003000458e4c5f8002317a22ac00108a906460008190955f00045575061800241822eac0010ba93c360008f0ca37f00048df51b7800246da381c0010e05175e00085d68a1b00042864531800214c2785c0011e15319e0008c669c37000470d48638002218a15bc001056d45460009150a2030004880510580024412723c0011c8d0c0600083009b3300046cc4eeb80023baa6e1c0011b8534260008d08984300046104d8f8002363a2ddc0010b751ebe00087ae8cbf000432f4c69800231a24f9c00113e51aae00086aa93cb00044f250078002401a804c0012011034600080d0805f00040174ff780023fda909c7550e95484608688f4a133450484c84e4a41f1a142b6520d846215fa905c2ef226d48264ac865512bd1fbe3f784e4a40f19545cf51a78b4a40da8b2c64f1fe145560008ebf220144761138dac98fb051c63e5119927619644ac4c9f8a42327a87dc52f21f507d627e81f49f1312fc28a4f758b4a02a41384f6582022a9a5e1c64f17853d760148f749e73179c3ac837c9e43170467c4e91972e195c5b24cf7874a20f423c4ccb81661e8c02691d2998f17dc102c001040920a626786171666153c4144cb9a17a060a19ec33d2199321e00081171ec920ae07b813a8207040c09d4807879a3e022a8c5210aa11f5e0f682728fa316847ff47cba0aa44723e3cc8705a91ec608d85890bea39e23d2c11b0b1217d423a479d9eba37c410c8f8e88c3089410f8f38819b167c2c940699d22359410c8e8880cf13cc81b400188c200043eb40138992418a000ccb90026000417f84c92231004e0098cb8803b0f3479040138002007400986230c9e1ec2009c7a5002600741a4879c80271f5c3d282d90ade000417f87d1194e03340348067198e1f1c0098ccb0f9617242d48f888f6333dc4038349061620aa000c0010f61446680a87a4800315d40004b0989da2c2275ec2191d79384606081b6803b00743e84c878bea11e23eec5a30f051e963e886490fb91e3608d8c86819702a48dd40c18b464292031c11b1cf201662fa82d0803b195c3d240138b36405426280130a52018c06580c100d2007481b9119214a016428984f50a961e3466d8e108027018c00e8013214a04826cbc21b1b2d44f6307862c8ba313cc2e850d789e614525f5c5bd17d542ce2539046a093088c6da500588921a1a7f8c65117693e9e21c86449d0745742cb4e2d8caa2d7a706c1071d19321e27d847a82cf059c64341659c1a05940b18e829c1b38040b08e2c8fd315ec7d341678fd2059c0b08e0c9e7f02fc03e4ee798762eec5f14e39812e38026fec17b1bca41d26b6c24f1c6534be322835a908320fc4204d01818e1fec1ab4cb5930a3fc262fc61f093634042f685f5155d3126142828d15512c767fb8478955f2abc58e4431810e10c2597c64f165d115e323864f17ad115631985f70323115c22a802e831f04ac0c4818f03223b9a5f9ca77142a0a2c51c445d844a11725d4c46920451dee29085a91bf9049e3bd81270a952e3e20c89d4895b12b44c549fd9ff230ec60784a317e5271e1d68cee83c307846bf81891ad91c764e38c348cd7129c4be433b83360cec73b43f59e7e38e41288f468717140c2808ba884eb44f43124199889e12620c2c8b1021a240a082c9fd0c9227e206cc911123e129c4894099971e380201dc2d1055a00ec832908c80773a8401d80991f52419416b83f5049a09847cc82331bb2037413a90911ef2061410e866a813300ec0cc90d105ad00ee16b8ea11ca200ec1c58ec501e2066486f82bb020a093416882ad224a3bec0b2871d1f52036404c471d8716437c082906504ce469c38e41058716041414b8fa88e3b065c1b290d706a60a9c30c82fc820b437c6308e511d420e2c0cc90df05763e6438e81651df6449408282d08e3b094406c8ea100763b14078809887eb0664026871d01550e2e7508ec51e3a066486f82bb20ca0b5c168838b1ca20234026871d21a202b47d483f51df605841198dd91892)) (q (ReplayFast.packedGroup 6 0x11fe9518bc7193620ec265862d234617a430782d10b8e11fc33f8fd6978f4a8c64d883b099618b48d185e90c1e0b442e3847f1fae283c5e352a389964a8c80a9190a54740544da4fc587a20f3c7e290291f9510c613d8430993f0a9464f49898a4216a42a949499292269c4c45019859e0b440289018934f26c44d78323134e128480a92d0934f0c8c2b992a3135e40542e38fd7134e16c44d952a389924a8c4d752df976619545e052dd9e9a376410c8f789313252496e898913614ab62a392ac931312841918c790c5a41c42f18fc913122574254899ea5bb252403589b0a44715142a19223059d4b6e62592d98caa30da035c06b135d4b5e65e846f1e194b5631a82a9205a437c29e84670bed01ae03592a38caa267a61cccbd03da2f1695182d68ce3195461c406b8646329c03591d71a62405431685e90c1e0b442e38fd71f9211fc3388bc49f930c8c31685e709e634945a0447f80a2048401583c31f9222146ed854708fd01ae262897b0ade01ac1918ca7131225744b58ee7134d4b4e1b4860506b501fe1c383d280d71314967832309ea168493a863d0b8e01fc0358d34a5a319244d952cf8646449c89482a70c26366c82091c301fa03dc2e282fd0bee4b362ad820c9dcf0e1c1d683d297372eec7738b9a999318cc664519790c6363c5a150478006207c1d084f90b42393c213804d0002465c05580c50b66412a734c3510c3213ac1a686450fde10e4201909900560552652c4a7208d2dee275903696eb113c6524b6d812202341384b6b83da169416a8b6b0be639a25b5c1ed0f320b548df85f310c121fe82e832f02160e0c43f4abd937a2af237dcb7516d62db437d8b7aa5171484221928aa59714842218664a59313b45344cc98b463322963c63319914afe5b08cd50f0d411e0f692bf208d375e72787c7074a30826decdd71bba15ec6de52c5808626ec13952c383da1e6465e82cf071e0e7c6e152c18a1a17da95fc8210706042c8da85f315f94af61d08b089e1b3c343cc81ed24fa2bf472783a51b850ad615a823b25770cfc45d8f12a5730e4c6e152b78b4233f295ac79903da389c57e85f305561ebc8da5299a532257a959c1ed073649f2958d2ad19794abe2938e02a55b49ec16748138a8e204a955c3bd2553134c24a511b83d23b02780c4d3250d20d688d80ca80c7018c41a83951b312f865f08f009f27020402188851f254a9e94882a9205a437c69481f11ec5314e1ca8dc28fd71fac49f4b71841e00648444119841e2022089c1190226218a58cd1e304d906160c2897c94ff29fc5ba8b7118a62c62952ce6516fd15462f49287076a370a0a6cead12da15444b4413f827a04fc080814ca4af28ac40f9257000549f63e491b7236a17cc7744569a33e15a22ebc7d50bad48761a2921ca3f347e48144d099a121ec641a87b0975320d493e486b8c6221aa19ec19b06791e9627d87a486e70dcc5d4445d806e11728cfc61705c92f860158be0a1a718e486943398672478a7bbc2f7233d3bde2258ef687df18dc1f7827097172e2c2c945538c12154a15bc635056d0fe627783f89b370a9c7bb412f81ea04ba140c2811b35098e2cf8262a2bb493c4d550afa15e45722ead19d0ba93c363cc8f0ca36f1e648db45518c0e15426cccd9925094a8e0298748a54344fc883813c80bb046c02e4d09906a342294fc929094e24aa900c5e724014a7666a89c8a48f491c20180cf0252196a922c64f0cd514362fa833b228111a630a862f0a190c26327830886eb17dc1ba8469221d0e761ce82e89dcf188c773450d8a1a491294dc7fb0552437c08a9224a53312cc4be4e21883e2dfa1b6d03f093d0286050836c873b0e741c692371fee388294bc1b309ee43b407c817e9c1b18ec31b85f701f6383294ac4c320854a4e4be8821131533b667685f6a52307a4906414f8186053a93fc65116051ec608d87b11cf207c493f47198986410c38c45d79d7e175a5a8c91d0616233a570c26516a128de25e928e86130c2451b830b15c14a3e1b1851a982330442228c2a8cd719ac4c54ed9960612c457849e78c9e279a707c651159d37e62e4870c990b0a8456e4a43897229ba508c521190926fe4df8a11012e290a6abcdf91c1e355c76c528d8a424a2e1f385828bff17f42ff52898676066c55ec12905a1214642888b8950f2af454349c99392113c0a88d02a50f17d424a5285859e0b5c08b8dc2990f321c16a5283833a127290ac32b21bd235e46b890ea41b0aac90a4af5854a48322c1c2a50b0517fe2ff860115e9176627585d8a4a7494c13645d98bca1762940c0e304dd49fe0f48ff6a4fb13ec08d8e4f0f4a11d4226900699870a946615031866640c225ac4b5134149ee1ca82ab246d49e64808a7b1ce62aca93bc653117949d62d08f9a99cf1684673527388a6401a1d3d14d074d49c60918e008e7f1cfc8804f29854e07a40f88f28a4df13cc26852558a824952936c64509d606444ff84e08bb317c42ec8644a4d709c413680e512e149a6891871124cf1704200526581f60482931c04d00a2060a930c45321ed497e7fb84729deb08c40a38ef4a307460c4be4817902e284a92ec8d324b719244674a798c9e29e23ebc5a30fad496661784b117d1495e295852d246d3ca67fb8c1a9dcf12d47734f078c6214a45684e5f9cbe3c1c0b18f28a1ef) (ReplayFast.packedGroup 6 0x273e4e7821d102f3e0c1e68f86870f053431184cf18720e1c16b87490036014c67e863b0a2a26041df8e6122b10e1e0a6929118724a9c12486230aee149c2678e070cf61a6c38f85470a8a07c468f8da71b621f4431e81b5035a461c2758abd212245543fb9103080a35bc66186230aee133c703867b24ca205c2b18f7b070e489a6d8c14d0c463acc2bb4da786d2347e0a681f118724a9c31185770a4e133c70390d106ca347a661ccc318e6191c469821f0616235c71f4d1f8cf61a6c661869b25124b4c141861524c9330e44f8fcf0616226a40bc81722dd31ee3278aec902f193c40b8a5714be27045168cc3148919b66bb83151a6a1b4435886f7192e347c34c8ee288634a841539018864329dc32a8a66837f40d41df8e60829b053417f81bf06420b5c022866d00fa03a41b44321829a0bfc19081bf8862053417f81bf05ae1d242678053197618ec28a8730837f10c42bb8527029a0bfc0f681bf099e381c953867b0d361c7c3988369036a45547fd48df8ac6140e3bf902b23890e1e11389ce837f10c42a2854721a2133c703867b0a0606fc31e84eb070e2582281c5770a9a26d432a91848863053417f874b08610c861908c7a88630d740a682ff057610c416791d70ed240b416b85ef055615bc107850318ca092c61c84cb0e9217243e880530096031421c829b1aa6354468a88de9aa7354c6c1c227044a087c796450386ba053417f82cf05561da410791d70bde17d416b902d05760cec19c8c3909961d243e8801b00a6012c1e18cbb0c7614641b28cf909c6440c2d985031aa2367c4488d15042e281a281c5031aa734c445f4bb9842e369c1298d52973b089410f8f348a07089410f8f3b1e5615ec799438b8a062e741c58bb8886315bc6d840058da610c44038d7704f60c6c3508004886336cc6bd8d831bc210c46f64031806237442bd8dba9bbb03248aa91029b63053417f854703da15140f892a71b623706198836525a60a6c306834b018a34be2e48d2e9b630bfc9538369066235fc80a9103078a3626730906c9aff132c0da8513015602d431e4d77843e201e4038f84806b00d40198e008ecb3d843b28f6a9adf37046f9857b1bd122464488db0834f036c0d34d3599fe3b2a698c31b0d4219dc3948e59079a395a67fc3cd1d9d2bd606b81a6941f014c02a82d68e6f35bc6c487371afd1b760a6803b0dba2bd467f8a0e99e32d042f885ed0bce33c267fc4a10a3b13cc1b1851c8cf30c743fd8678978f13cc166854508f217b431e4af5829a00ec36e84f315ea1f1e442804700921f1a57aca0f0aee149c36e84f315ea2f1c34285630ace33c42f686371a2e11e467e836322d533c6279863d0a8a1f1c16491170a292f1e0078e610a4e13cc31e85450f8e0b2488b86151ff52bd62798543072a0e942a3863d11ce11bc33d4a0f8dba13cc3a585c50c7a15dc67185430a8a263c167902d0d0a157c15582490f09263e7e38cf11bb11b7636e8979934612a44c648e7863a308457d86788f0b3f4c7e6857b1f311b7636e8ffa8e97221402382d68dbb134431785050aee32042e185610abe19fc7308f8b1bd6150c2a38d7722e23d5c7f68219081d19fe2d087848a0b2214023804905aa17d423b403b864600ec25091d70c5a40542f185e90c1e3f242e3826712be19fc4b1895512b214147ec426785a222140f685471cc226041e2403b86461d2c01d82670c5a405430785c71fae121633f895e84cf1d2c2b786dd0b8e257c33f9207064634d419892a111ce3b2481690df08da18f424290351302099c1b448e786464a847649103090b3f641e284851f951b761a483450ade1b744af474b864613146988fc880770c8c7e7803b0ade0c8c3a583230662431496b92d28e9718d481690df08da1c1a198c323224e0a9c3098347210e48f201dc323178e0cc46ec803b08de3f041e68fc70abe33e2198c33106460d241a2847f25ae1d2c47389790b9226060629035195125e67e583ad0c05239e2d486038caa2672198c32306920d142b783308aff48dc1684331a5ae0cc223fcc6519f10cc648e893511d626a415282310a423bbc2bf414d829a12847038b5723ae0c8c950862d202a17a430790a105a2171c028812100560f0c4428331141e3b248ab8fca86630cc47e28ddc866316ac49685b5094a30220a6c47f029a258423f814d0662180c847469ba252366c30e80fa8c0711fc0a684cf20ae49d41c3c38712fd103e52383e714c10e1e4c6896f13320e1c75683e7081d0cc623f89b5029b053434d906b0c0505362b786030d36239c19191a318724a9c96981b5010217143e88927029a19244c7414d829a0cc2493c6491241239e32489808d37180c8d183450d3615bc36ec95b121a22fc4c489248d37180c34d86dd06460d148d1856f18721d2a36ec323068a468c2b78c3924ea0cc40a689191dce243a198c9271dce24c20a6c2a50dba08c4198814d0e011b7645b898911cd053639786dd02991d2e4c388e3122624ac29085a915e91a6e30183452346244449488c30ade26244bc460392be1a6c4c591a3064626dc48e86030e9630e437f92a711d639cc49a46038c0633fc2b789a88d371a6c4af51a3a59e418a5e3c88520820b5a34dc97d13160c8c80a92cf068a110449a891d054a182c2b7927513521a6c4b6447f88fe0c8c4da83232321))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13142bb915506b522be01d800509e60d9428c48a9a44e2582443c2db0cc33b2c67f8d7a862f1fec38f4267800a00ec2798545001e18f20f2d0d11a8500ee0028267059e0b5c40b9127205a1c7c93d8267059e17d4002803b23ae11cc31d8cfc8077099c167800505560b5c08e8817224e40b4268803b0c460924950835d0576260433080b30ade0f1410781e5062e237235ccd83117d0c5e6ef8b9d1772367a0f2c1bf0662367c6ac8217038600f40f286b90d420c5c16d8d7a8cc3099c92b8004866335dc698426784ce19842bb42678662198431685e9202a099c7374331800a205c0f481f1066211ac2378549072a323c894871f0ad90cc63308005102e13444c083c506611dbe3fd879e866307c40f489810c4e151429e92d522e21dbc0f08197066234ba3b7d0d1190615b47fb838122561012330c5470cc1137e26f876e8cc3221c40b88a903d2001402c811d0dea02cc1658115227a19844578e610ede183c45f48af816a237a37ac6f5103e3fda330c5270842159c2b28e610ede19ec2fb8ff70ff6207c33048a9902e001464188a900aa07a41ca856c9153221c0028817227a016408e842103d2149c1658115115222bc730876f0cf637ac45b8615071622fc7ea821f1f1d22de2fb829b017e3fda457c6851a2e237a454c1e92122425c14d8e61017e1dbc33d8f28910f15bc268484b837e086c6884817800a07b42d188168077188c002835d00762522423c64911a5205e16782ab205a43fc40b833904d9205e16782d7023a17cc51591988b7f193c5a8457fa06a0da22b6cdc30afd137e702897880b3016423b43cb9b5e0f2c6d64415a3a6391c388406b9b660f447c04005800a01ac023804923a5001640b8e07099e001403586310aee14a42cd91d30d362f142df84df06ce18f420a82d50bea17a44238e8321f6221c2b6484796d620c684287d6882b18c43f291130aba10542c845bf8c622bec3f291130aba08d42c844df89be20c22b6c5610b7a3b6c3f4880689bf0014035881723a6221c1b885770d36166c2948e07099e48348938631041618f420a911305aa17a42b685bf0802137c4234831902e133c28d8830908f0a0c8a7483180d6205c2cd857723ee326a40bc00500d60c8c5e291d29023085c6db4509914e22a428488b4886346bc2c9400580d6001419185770d3610c48ad469b8d0a16562af878a8863001419184cf0e51001629e854703e20014035863121be10c42bb92650ac618542678d6e8863001486f853d0a8e07c40358631068a15bc09092650056189c1e18d8886372af4468419b8b2616540498204800b00141b180050336133c2a281ed03d201ac294857706ca381c18d82430b250c6e2de85610c1e1cda0cdc0050646065c0cd9063202a0d6a0cdc00506ca07b40f885451afd00160358631000a078426785771c0e14a494881ed03e2151c34d8369059a090c38891230d0a16f41ad80c3033602ac66141e186460da2002c06b18c6001426785470e221a1406dce6122b50016191800520c640540f692d2800b0c8c94484310c46318c868806b0c620d7415d84cb0c4e143c43581ed053636c4062909103e2151c29e856f24ca0f1400288bf1146256c48680d783fa355a002c1bf131e036c6ac800511ae07840fe831a800b263c06d8d591b22035c00248079c7622da3f4c7e919ba368410e8f488fd33dbc8248f368fcb014c93246218c86188239bca7911a11ca62a38e608def45944b046d19cbe228a18ac31505b63b4a336c5f70a564182330c84b108620c440887e5103a211a18ac21f0cc20c5435086770e52391206dc1bf01b60b6c69a41e183c21bdc3688c970d622bd439b40db837e087c336866101aa036c71140318062086c10e8dbc806300c47c887e91f5900c610f80308d4b36cc1e78f848c1f3dec307821b043e3732307cdb5044e3dba0a6c8171b6901ae0358043029a41c43a58885008e0124040832305aa2bec9068cfd0186039c07484cf0496168c4de86a4837f201c6d9406b829a0d745e1806b037e475c2bb9127029a2f1481682d70e92006c4668e61077e03146ee41bf837e01ac0a6907106ba183c2bb81f103da14f44578bc385fe409c4a448af8cf61f44059869b254e1c7c81c8ebf0c2a49949449105050622ba307c06b029a0c8c31685e90c1e0b4402881210a8e00ac1e18e6112b906fe0a681bf12d726c4474c651133d1a6e18e869a837f01ac0a6832316ae18b480a85e905a201440908c390a8e4a9c01592d3037e2572466cbc3178101ae0a684a1099e132c311832300d636ec893920d178a0b3c81682d70bde1d2400d804b1a2a370410787d10786233496982cf0bd217bc81685f503ae0d7415d83651aa6354447448cd8a1a38bc466896b12b937062b784ce9b773454267832303e215142b792a7099e0c8c6e08d7f06d136c61919129054e0bf48e18da78ade083268ac4cf064630e24b5cd771a2a25aa1c3c64f14e105361c38043029a188c70384cf110a011c844808115f6483400b80c301ce03a41258155050609ac71d91669a3f00ac00d81208a2f0d9428b4ced8c76145220cd1b50b46106431e4b1982160b246764419a1fe013c20c919916321dda1c3c3870cf2053431185771b62347c0da9155204935be7308e529a3f36c40a68623099e146a661c2831cc2228a55ec64f119d) (ReplayFast.packedGroup 6 0xe418e83230cf2007c01d836701b61ec425784d302be0aec0c6863b030605f45a9854f24c600da0c6c18d0be60b1c2a5418d85aa3aec0c640db8f62134c0888117059a0b248db886323a615dc67e8de5215a095431d8b5303b605fc2b3854f093900ee00f803b01b6150c85240db8076151c01d801f0cf20c8c18e80391a12411426980db15f60b542f492871646013c13f868e81b7342473d9045022e0b2443182930aed00ee00f85810cf20c8c01c803b058e082a01dc01f0f620c8c25784d301b600ec16a40db803e1ec433c83230072044408b82cd0592218c8db91d30aee09542c08de509a615dc85681db0ace036a00fc361003d10662379112881f2aac67543f5881e29ca1b9c5591d51007e00f831d03e207b41b980b5212a02aa1ddcccf1dbe49ca1b9c01f03d207c401c82c70cf20c8c12a8576868707a412ac527021d082e0f8818d83d214f40c6418f83fa22b202fccef19d60f3470a8e0100be058c735418d8aee043e44991f1005d034e3b58ea480bf39f41e68e7e803f043c00f84f510d61f442d09257191e4834125828e803f0d8c0698afb0072043c1a183230aee0b542fa85ef055a063425b920d0c36149c20c8249063a082c553833b003e157c386805f0f46063c70541a79ac208546b1418f9aa22bd439b405f80be152a0c6c61b063a166c8e9863d09d645ec8818aa7170e165424f40d38646043c1a185770a4e00e430d84b7241a0c7417f810b0592444c8e9854b206618dc2fb92651d5210fc227848b0096034c91d8363031904b66a88d110da604b41fa418d849212dc23e835d041633343fb915b09420634476903b0ee61cb422f9010831b143c6a88255031e0c6c6c3809d079a069c0c68d8086870d0c01c82d5055a2a9c8784343821e147419185770a4e444c676854a821f19e41918039021e495c26984af241a19ec95b83930746370c01782d501ee407c449857683af033c123410f8646043c33c81d709a63c2c6eb43158bd20ef4924427f828643c20ebc323021e0b540eb84af007717a42f785f522ea1fa401d41d7821e0b542fa86791e1611d20e2c4730c76152a087c323021e134c333811d038a49f405941c58646043c269811d0f9200e422382c90cf20712087d145063a00e4087920d2226082c0eb804b0166407c8da41d7864612bc3f4867b222648348a282c90072407c8e991b50aee186c2fb844f01a6090c71d8a0714123cc4502410f859219e4191831d0072111c3e4811d03ae25c484a810e83af04743e48039088e0b2433c8323038b02d4087c5310aed00e601c8005008e2214844808100862bec00b81af0d1d00e60028581000a043c191803900c6132a087c0050072133c26881b309f6146201cc00500720c8c8eb862d202a410c2f185e905a2046c41d85450c7a13c465a403ba312234201cc039007600142a3904309be3d5c7e78deb044a01ce467806f8caa232201dc0051752381c33d8d0d000a0c745d48039208a04f4703854702be0aec01d803786ba37ac7698f571d5600dc078810f0d2201cc3588677034601bc79183671f7500ee0028ba91c0e19ec01c85430c7a13c482290a50aee19e408b82c906e616ec64d4039800a1e34703867b0072449c8949143054e07a4088857711be39841a48e528073456c0028039197a0c5c6cc8e6106f21e3482188491f9e006c015802d254219ec1ae82bb0aee237c2b385630d360eec1548f8b03ae00ec88081af06d2039418a8dea8077398434290430d7632d201cd15b0aee149c002878d2086212433d815f06ba39842b385630d363e2c01c8ce30c7a37942a2803b05aa0ab409e83631fba37ac7698eab1eae3c8c0208219057900ee08881170592140c85681da80731e3442485771cc2157c2788c8119690016002803b064600e4282926f0f8d034e1548d2906863c4a01cc03b0646034c01c86f721ae0012069c03b064600e42bb856d03d2001400c802d11ce0aac23385331ca500e62b681e9000a00ec2b6802d0032239c01c846f08e20c8c2a1851d09be349a01cc03b0646001401c856d005a15dc7308d4519e2320464d403980760c8c8e986dd000a495c2b680190aee40cc0598cfd0c6e153429c802d11ce0aac2339117191214cc2b2856314f209fc0df829b01a600e446b8d588073086446b81c51c6e00e471a427f837e25e413f821d1f6125e60df8d9f042a34422b6c03b000a25e42b64af5a29e2aae0b382191aad26f63278a6a92f319e41d28547072a48dc473456d80760c8c00286790ada33f431d8dd7023a3fdc23984d106c6146213fc1bf079a396404e8d111ea609fc7f448d79556453a36ec03b05fe0d7436e89488adb00ec1668679064600140f88bc71fee134423b403b8e9600ea1b8ca0f01260dc42b643318caa2c5201dc33100760b5c002919d255a474a466c68518ca1e2a198c547000a00ec31883310b361f842bb869b09a239849044817a1c6471c89143318076001440b81ed0ade18c42cd863d09e626041e290cb1996424431192a106ba0aec19848b78512051c7584331a412263c33081bf06620b6c46b8d58915f431496948178076001440b82a70c6215dc2ea8c1a902f0a9c894863120c6184c23382678a5217da01dc267224e0b5c0028817062e0b3c93d8267224e00ec4578369035a40b400282cf0bea2d0440b8317036a)) (q (ReplayFast.packedGroup 6 0x47c42fb86110aed04b618b81c9003e3664295802d0072402426f86110ade17dc77c837306d206a40d7818d048604b416b854704f2440c28885cd1656448c0bbc56d0b2904b618b81c9003e366400d84df1a1a0dcc1b481af015e00b41218039035206342b790090c223be429585f700560d7415d82cb02ee105431e854304f2440c2e6850f0b7604b466a856d8ada2e522ddc48511ba356c35c8c4e8a1f143c0968cd50b2b267c2b6c03124b90dce0e48d0d003e0c5c6cc801b00560dcc16b8ae106ca1a3a1b9c4df062e072400f8d99005a090c01c856f0a56006c015837306ca0fb42e48039003e184432292d28a1f2ecc5da8b2715ce2ec451f85311311137e18b81c9003e366401c900900c615dc30d92aa86e7166c20a912305960d0c1dd91ae84ff16a450842798be617d48808e2b233e0e02117c9170caa24720e4c01f039217bc16781ed003e07242f782cf05a218e413f81e5016a436428c41c984fe007c01c822f0c3e0a9c8a19129224e09e417e81c9041a149c701926484f300e489382a720322ccc2a08b42845f08bc0f6827f003e00e418b837306d206d40d6818d04f2437c16885f50bd2127c633919f22050dce13c801f05a208bc13f803921a24244653833b06ca0c6e18d851d229d09e6117805105960c5c13f801f00720d0c123cca70aed08be117801f05ae338c61c847124f908be00f82cf055617a42fa82d7205a09fc01c8ca7062e091c1b48b792512090c13c86bf093e08bc3e891d3201a15dc2af827f00721c3400f8ca706e600c439b4247803e0b3c2f985e90bea0b5c816827f00720d9414d92d30186107c386824724ca127c00d850a86e7007c01c827f194e40e213fc00f04fd0b6e33a80b52122003213fc01f00720b6c308869304fe44a48a182a72386499480c92cd05f909fe00f803905b61a4c13f8547178909fe00f82db00721a4c61c898106e61dbc804827f0b42184465d81f10a7a17dc1548dc3115e362c70f842387ee1c421b9c56f05b700e416d91432252449c13f801f0c3e0a9c1b98447022a207c3364315811a024c100403180621d943df822711210b6e2bb827f05b60c54211801f00720ef42b682d705a20ab48034315812202343fd871f1dba0c5216dc42304fe007c28782db05ae0b4486882ad045e08041bb900685b709fc16d84230a1e15b459584df21a208041b783c103da0fb226fc01f00720b3c2fa85e909bd15b621182db04fe007c01c85950c3615b22cac01f059e08bc95b456d8596402433685f701ee134c80f44238a1e108c2bb450f8ff6143a211c03905b6007c2b682d1059e01448e184228adb00e430d8f008a3b141436d44238c361c0c95443158ff60c5438f42db84fe15dc01c82db24ad0c562d2842285b71474575427f803e00e416d91272252450c153861f04fe1a4c932901905fa156c843427f80720b6c30f82a7228644a400f827f062a0dce26992652032407a18ac2a7168604545db427f8aee00e416d91432252007c13f82a7255d09fe090802304fd0b6e00f8039062a184463c869305b612242b68373165614f42a285f70c7a13fc19d84e886e700e463c861106e60ef42af82a90c8a431415492d306b607ac0638dc28adb00e400f86110d2640b416b87490036142c32291030ade0f02298cb9d0a61152629e926485b700e418a801f05b615240f08197037202fc0c686112012127a2a4c0390d2630e401c86111906402429e85f7055a485c68142db8a920c52096c98f037e1984281812d05b628022a4c01f00720b5c16785f50c2214ce90b8247093d137e269874900360ce61e081d783ae126218ac577062a007c01c861b06720b5c16885f5055a0aac26f450599d6087c6ab4339867200e4293850500a20b2c0f481ed1906043a282c0390c360ce400f82cf0bea2de418a85048a63367c10b8db28a0b0aac81684d3095e444c3a48c39250e474c00d804b07da090c28584030a0a22a47e7450580d63f3c2828217043e3682282cff31cb63e847f6857b137d0c562bb801f0672141416882d700723c340f883148a0b007c19c8039023a4a6c282851d85964aba282c01f059e0aac01c8505077a48dc287c7990e3d1416167811d0072186c223849525ae0c56641831486730ce42bb44d18c9e284a19cc01f06720b4416b84d1055a0aac2fa85e909bd140e425898e89bf007c01c84d3092a0ef461c81f1062e00ba19cc5770072186c268801f09a612bc8898cbd0a4e0c5c932900900a2012c24a85f723a6159c19c860f100d0c566e182ad211a0c52268c01f0afe007c26882d703da0c5c2bb801f05a20ab416b8039200e0c540a1836889a3007c26f84d105960aac01c92370aee17cc2f48447077a12542378b9923a6101419d865a89a3007c16781ed09a1137e05f80c703720da2268c115023a00e418b92250aed09fe15384d318bd095629e8b42845f283c591420b921e07f44b4406b80d63e2a0c6c279220e04e202ecfbb1b960f447d8403b80ba12bc33d401f803e0c7431883610b720d8c2b586350c5e1fdc3628037831619f200fc0371a1a007a01bc01f0b02007c01b818d0646134c01d418d9a1215243c1403b80720c8c33c801f007600dc0c683670a8e2bec16a85e9250e2c8c027822f21e10636088811b022e0b2488791f10aed00de00f8581006d036e43185f6806f) (ReplayFast.packedGroup 6 0x2d2c6179021193d07963178529073a235c07d41db910e0aec40e812901ae0b3c0f2805103ba424431788df03b62524870884b0641128e6068c3709462fba425c8b725b622645548b5f188a2c5471e89f883b713fc31e859b1096076c96c49718c4a1dcc396896da3c2208465f4949859e07a438f852908aa090c46b48878c5e19fc46f881d057604a406b82cf18c20454028871f0c5e07a47fb866d11ae221c2a2917091cf41ec8c948df857605d246bc621224522a680e8b11171a239c4fa481d85762dfa1ced19d0b1a401c27342bb8252035c450801f0e3e0b3c02881e9073a3d8c09082bb01fa450215dc0d71142007c38f8129059e07a41ce862f0fa2347c15d87c98cf21dae425827f84fe26c233cc5bf11ad0aee294859b0576499c40c457d915229da273d09b23a504a6094892c83b7212c40e85210b5222dc32a89e9180a2d342be8c168253035c93a832b03b619e468f801f05fe0d2c09484e711ae237c4d344e789d6139c84c84e50bce3e9a33cd1c31a3e49d42cd85330ed5076e00f8679059a1f2408e8067073a218c2cd90ad0422076a473cb5b184a31f462148a98cae28e206bc8a901ae0b54473892d82ea1cc244cc65511322a72473c5450a6522de86d8bcc9153023c0128015011a02fc063879f041e06dc80d832b0f231e5c28e879081af0b4417f832b05aa077406b88b718c205d447388ed115224b2473c9b511da239c00f48a985a20cac00f839905aa07c44da84cd0e2210dc1f181f92036030c90590cd115124b647689b5003e077431784ff0c7a166c473c9a70caa226245bc0d705a20cac1ae82ff0c5e1f4445b88d71292237e425827f916626ac49b891f133209fc47648d791ae193c36348d78bfe18943b9873b0c9e22bc813899707ce25b245dcbed07ce2f2245bc62f0fa20b540f482bb18c249a43888643163d22be4be8997126a2f9c45842bb8486448a06bc62f0cfe0b4419580d7003e174416a82ff03d207c41cd8ff708ee128415d88869133299c6188b4d0d9b0a2436642bb8bfe18943b9873b0c9e19444f388e923c22f2c60a8b4b028e226206bc2d505a20cac8658cf3003e174463087b705fe18bc2ea8529073649a438885f708ee00ac1f284370bf2128409e815b057626d4456865514ce2c1461880d713d122b64da88ed052e22a632a8a67180a2d3460b88b713d10aee31287730e76193c32889e723c2305415d8b4a800307a40f880011fee0e6c77648a1a03a414a00ec01d09be242a00ecd11003a0d7c4c7488d9162195c45048718c5e3432429d1ef164120e64fc8b5f162a4754614427f854a051c13f4417a40a172420b44e789ce100c067812909c5200625c80599002016240ecb5513de302c60f8b0d17a248b4551481998c2165a3fac88d0fea20e440c8853103a21c2449c6570caa2512448d1c30ded221e4da896f135626344cc89a313621114280877a90d7195c5c4484b98962f5458a8c0f155227e4614922d16bd21262d4857c903f2e045c8480788a62a9a3e3caa90e07195c5424591805e1c0c07b849887fb0ff42e085908f7f167c23a85970b26006c933478d872a48da3b7c6b11c2d1dae12192688ea713ac74242bb888a1d4a102c205057600ba3b2c7d524d91d7e53f8b728eaf0d443c084eb13fe1fba3a9c14709b91d2622382c9022a04741028cce8e6f17f430087158c9e2c2a37bcd290dba3c4a00ecd91003a3c7a36ec24511751b4e74281208957193c25546c78cd626d2362cb2b0e2a164235fcecd1afa0f3476846bb936226d42d589b883430684459439d823a0e720cdc53703351ae608e925e8d630e9462942db87464ae20cdc20505b602440cd46919d1a16ee65c80af018641d22ccc4511a0916562ca892d1439163629a82bb9b160aea2c2c0c50b990b6e2e3858d0b0a0b6a2cacbf50eae2fc226fc98f110e06fa23ad19b04d90fee8e9859b1c8e3a0a1b8cef709da137c75b83fb0d8d016616885f30bd217bc2fa847500b218ec1b88e828adb269432a89b6873b3fdc1ce41a1934606844a6418d832a0632299c63324991446455864b116907162f985f524f60712287d0f107850db61548dc31b160db226fc02b09da0ffc75b43f1a2020fc410042798a6a00b488082790b820ff48d94279868a440412185c107fa09e220ac65113410dce30b875883231c340c88c7f07fe162c6e18cce86db17cc15d8dc2863b2fd42588c3c862f090c21842db8a6a066c81585cc85770fdc3af42798a6a16620f0c64b160507265ff8c3f185a140460941758ca235e2096c649123900e624c83d7093d007e01c801f0e96011c442908901020c7457d82d5002e006c06180c50bea17a409c835b0e1a1d4c24f403b84d609cc2cf90b4803f07242c0812d224e00e40e4801f225a09e401d912902ea18cc31881ed0ade0fb48438d17068e20541b289e5080905d605a817503c109e6096912703da07240969129022200e400f912d224e4944641827903c215145a442798c3e0a9c269853d0a8e15dc7da87ad1cc2159c24982fc825b07242c0801f025a17bc16781ed0072007c0e4812d0bde0b4416786330bc618bc31886350bda4b4c0d4818d02ea0db416d403b89a600ea096c1c9003e00e409681ed197a1e6480482d7059e4a141b785e90a6504b618b81c9003e3664295801b005600e4804812d0552))) (q (q (ReplayFast.packedGroup 6 0x6448c483f104f2193c8c180710293194454d4071a472194460a8b0310ee21d40fe830b088617f42cd903b0ee61de4396873b239a1b0c197887f20ba0c6c2918525008207740a4865d045208ac339828700e10c6e2cd85290886137443f83e5103109e600281ab01b21e7c0008cbe832314a400f81911c4e07b495a91d30592480c3d74001803e046c68484fb175212e400040d9800a06ac3cf818d003e1c6431790a50b3617fc2d184f7036609e420a80d907f61c5418d924f061640ec3b9872d0e76193c8108c1d179e117c7618ffc87f7193c620431b8c9e2fa206cc31b07f6246c63d852101b2193c53e8aff16a208c41f3883320750fee18590270c9e4084303431b8636193c5e4431b8636404c327852117b62f7c1fd8a90882b2cbc3cf818d0c5e42942cd85a304f20e74335862f214a166c27b81b30616193c5ac8b47167e129c81d87730e5a1cec4108ec31d0109e68b689bd04f217fc20a916f0c1617fc268864f14e24a3452f4415949a282450f8a4b149214841fdc3e7088a160a1facd0900c62ea43d882c724a906ae0d5800486271334858831283572dfc0d58352862734cc50c881f06560a6464c82891f5509fe1898f9683234b0c2bb40db8c5e42d2002c8a1003e15c400288a10f3e06341fd88a1000a007c06d8745082a185c317876f0322092c1fa864f04fd1056506855087f710544da43f583da30e41b080ee8323228400f80db0732339c002879f031a1d1429483fb23a616340f88dc30775036e450801f000a185c317876b0ede15c4107879f01b606442a8824b09fe026c67187c907ea1f2c6228c4b18522aa458a8b5f13f207f40a38c8a8f971f2c32a8b048f970fd432a8c3718622f3460b83e70dbd0fd65368a25145e29cc5288a6107ea285430485210886160a3e4c8a10c5e001430b801f0ae21e7c06d876b0322154427f8ce30f7f193c3ddd27f0c0219444748cbf153630bc5a58c1525162f2a3b7c02503d2036c90645518c2e113c38685c9233e10e48be4191803e18bc2cd85290c7a13fc2278ccf05560ab419d81910f5e07c48e940db803e111c25c8a75023a04542a880da8ed706343cc8d94831b007c25e8617146e146c804818d09311cae1448a848e0708b41f287108d37111c294919d0ede333c8e982cb058e20042bb4679894214522dec5bd0d36205c6114005800a0164450460f8c1e0b1c3f444a38486318490641eb894607ac38144a395522d7c4fc8c4b172230a41188147050a3bca0f5c2890cae27745908b8d03d62df21c3c299142a29cc51789c317e629840f5c231028e3bca094d01d00b315c400f400583d6128c0948387000a016431790010cf226c236fc7bb24263df233cc9370b4614cc5ee80d713561484369867915f11b4e15281fd0a421a342d489b48947128c0f5c38703d6007c002812900b2168c0f692c3099a42c4108929121fe08cc1b087e8894718bc02c8129000a07ac00f8387094640042ff85a303da4b0c29982ff0da61b7c39580d90c4a1dcc3968ca510fe2bca395c72b22ba25d422186068e5707b42d186250ee61de439686b3194a21fc5fc8f7d17f91b7e922864f0bfe18943b9873b17be22ec45746d383da168c2ff908b0c4a1dcc396897b10fe32945fd44a3a53e128a335c64f15b9128e2ff85a303da4b0c29982ff0c4a1dcc3bc872d0d66128c3358ca510fe2cea335cb3915b23df459a44a3966e329459e438791a246248b7805903d604a400285ff003e0e1c2d192c30a660bfc8b684a30c16181c4de460b8886294a303c521239a193c3b9866b2075128e3278a4e83d72dfc002812900b218bc80084a30a1a13ac19582cf05a207ac36944a3a03a035c5ee84a31152182c290860715f22b7c33cc9d3162a2bbc4248b008c0f214c15286068c1721ac622460783fa148434686df0b521c0441c45e9865630e2251d01d0af90e3e10787b71f390016002805883f3193c61740058f323c3495981ed000a0cac958412980b2167c0fc8b7b0252167c3cc81ed0a520db48e98577073e0e3c23a91bf1b8608f408584550bf21cc4858857725860bfc4b841f9825201640fc83fa87ff38b45a643fb8b3e0db427f903687e3193c3288b4a873b193c59c436d83da139a18dc64f15e109e63278a4483f3016444181ed0a52474c3df823d03f2007c96183db0a360d9c41841f983da474c3cc81f9055a1ebc2bb41f983da3b02094c12900b1076e24082e282534acc0f68005065604a416740d781ae2be43038b0c81af18243058c0a80b3035c15682ab0bd2228400f871f0f5e076c0f8900700b20db470f80c501560fc202cc1f900b21cc20fcc17500b307e402c80d70a1a1daa0fcc8a10e3e035c00f85f5055a0aac3d782e90a1a19e402cc1db19e6035c16382cb114217a438f833b1eee0ab4803801f0c5e17d477c85f30b36206413c863d086e0ffc0fc84ff00b20f840ba8321115a147445941f999e606d41b481f90635076e49680d7055a076c450801f0e3e14342fa82ab0f5e0ba42f9854b0b421f2215dd27516fd079695e904683b70ab415585f30bd217d431791d307f60e7c2bb4129a33a1ac48e940d783b6221c06b8129059e077415d810b19ce31840f2839d0e5627f444c84a28e5732fc96d8d131132117c6148c3b16be303c4fc87cb0e550e762ff86510c9e23a465f919512da) (ReplayFast.packedGroup 6 0x2fca06cc001070e048427b80d9035720b42bb40d9800218640908e650b3642b489382990c5e343427b82a705aa045c08882cf0b120bb46fd8765050600bc431825f163e03140578515094207ac2be8feb17222a1406c81ab1f2a392a141c4690a7217da12fc0010c320484732859b1c3d07ae17f903b0ee61d54396862f1632194c3af41d59eba07520dbca330cae29020c6c86308a90486000834d024207b40c641218242097c0c681eb00020d2430c82a70c5e07c4293857106864994047808d017e031c0db82bb095e134c14187e285770004153862f031a097c09081f10686467430c81eb0a4e49941a48c1b089e49d441f833083d70004153862f255d063612f812100021864153862f255e06341b68afc831b048400082a704be18bc60d844f08a6056c2b892af0a4e449c30c818d23860c4c3f2831b0492152c31d876905fe07ac2508515095d07ae14c81eb20761dcc39686530c9e1bea12fc2bb210e097c15d832123860832190c00105760bb452e425f8576048400082a70c5e097c5a142bb87fe07b415d841723860c841ff8001224e168c268844104960fe2268c5a32386117e125926a8883470c1258582882f000409091271c410c861ff8001224e148c090876905761d2419043ff857604840008619054e18bc1ff82cd05fa095480c43ff888200041a483ff082e2dfa1ffc12100020d241ff44418576048400086190c5e1a6c18942bb88be000489482bb09a211045bf84a389ea1452220c001024244a45bf906509460bbc46a849d0882467c6fc44d18002048489483ff87fe2dfa198c0010c5e1fd492883311dd50ffe25e8576866347cc1a890cc857706340908001054e18bc12a418d800244a466c412180020d340c680010c320a9c317833102420aec02882cd24ca40642ad8cfa870f449c5bf431b8b420c6a15dc001224e2dfc93a82ba83d707ac1c3436d8b460c6e29387e50a950aee00091270242063419882a722f62dfc68f862f1cd2408c60d4121866206340008619054e18bc15d8051059a048480c80fd23b50aee0c683312386000489382bb06360db412584d087f309c4051829c8637063419891c3041a000489382990576063419891c31a3e0fe41249275099a0c6c1198045110a16841cc901b018a399a1fcc2bb000206341988d1f0c320a9c31783f92046099a15dc2bb031a0cc48e183ff049614922c1c5a304d914962d1926a87ff00040c683218c3218bc189c5290fca474a15dc18d0662470c106818d22ee000489383310c320c4c07e90af07fe149414c82bb0641149607c8299099a1d4c29243ff800218640c683130c5e14a407d431380020634198812100a6011489382992386347c24b82490b060c6c1a8905702aa0ffc1894583831a0cc48e18d1f0242014c24b82490002449c14c84cd06a239a40aa8525862640740f545238122023405f921889a31694077827101ca0a72198c00106922dfc27983310a29125e8ce900723a50cc6000834916fe18bc00082a7031a119c60d833088d3008c0138458864338ec190445f80020a9c57e4441a0ae17c479c8ced0b2d105e20b851a882b3ce438843ff85761fa21fdd19d00c50fa62f882a7041a48ca198c4c30aed0c8654187c6863742c40dd87e91dae0c6c7888f15049e3c5a18dca030ca62852189d277070d0aee56d86570d8d06360009129114101c64cc83e712dd0006000834506561fec03882bb0c5e0634088861705523b04804866c831b00040c686ae8577000486f83450655063615d807100021fec0c6841f0bd10aee15d80710002107c30b82a90c5e13ac82b844f105a17dc29388288577000403887fb031a0aa415d92bb24290aee000807105521fec0c6870d0d16333c195900880e300041a28070856b193c46842879386291c04b8a1484ff02746d782151b8d09e629783e880e32dfc13c80710a8a2dea115cc49172206ae624872a80e32dfc00082a900e23b042a28e6480e30aec000822b035609e402880710c5e185415a827f24ca155c640427f85521fec774811508d106ae0d5807084f33da400041ab800206ac7b4422ba42a00020d5c0010c2a0aa4317852703d217dc09485710b7904a669486dd0d0d03665b78b8d07ce2df2038c001065640b40f68001065640b415490df2576072c028862f0dee14a403892650baa17da038cb7f00020aa419590df257640b40e586f70b360a6408580671a3e18843c58401240a146c2508071143215f447689b505123ea2038d27704fe40ec3b9872d0c9e4a4a000c00119ce01c206bce1d1d19018e2e080d0800b0aac88d4001800a01c42788ce5000a01c400080d70bae016403140d78252000613c81ab0c5e001403884f10c7a1c7c06c80010b3608ac19083ff06260cc41898cbf01ae4b6c32a8c45050e303a189c0d7160a30c45f28c37180a0a1e22086d284f300140d5871f01b20004038862f09e218f42cd822b07e2193c5a886510bfe300c5818be3185e30d422086068457185c94e8b6080c70014195806300e213c46fb8d990626185c4e483b5092d01c603889b500e203648c84071800a21c40384229809a2b820c8c64f230503660d58581000901c60d5801f0ae206ac00f800500e2168c81b92b5258605e41b087d680e301c406c800503561e7c00087be80e3036400281ab0f3e000400f83c9102e)) (q (ReplayFast.packedGroup 6 0x36c02282a5073a046425086470c9e0c7495f8ff8873b08e4152c045054a40721c3c045203a3794101901d068a036c08c907286872a945458a9104b62a62190cde5036613dc5f042e3808a0b048e9838301b60c840c882e28643166c96342e38c02189408c87730e5a0b8c32a8a91065e2a62171ca95151d0b062cd90a881b70114104862301b613ec16085a3206e213a160c20901b63a9c02284fb203a082431181b3065242e414d80e5252e05fc3238859047f0d1415290d483b7168c10486231cca213a06dc2091d4e082406d8901008a407430081db0407128482141db8c4a1dcc39d872d008a06cc27b8209054a080c11f825b03b50a960d9911484b73a04761905c847f193c56542038c9e2afa06dc59b0c62011410480db0f06076e3278ac481b718c42cd8045214a082406d84b11c51036e10480450c62166c85291d30706180431287730e5a0cbc9638acb0caa2b22022c0450412214406d804504120d0a06dc045060a082418588b8812f043444085df0c490116327891d008a193c11f901d0412188c06d8a4f158a2f2462d8cbf012e168c2998bdf1176076c5f485712532061416041db85422fb430081fd0a42080c5ed844503b619947db4203868a1c341ce85a70aa5076e22282030eda1bbc0ed409793c22fb45488d0b012e077c37381c104b608c41a28b3881b708243278903047e193c4d7901d047e193c15288b10c8e036c30091310d921df431284a1021a1ba435e88210dc2415415082e30ae20c841c383f90e1a14541dc863b08c617c456943f994ae2a4c8108c0903be0e7e2908cde870f311c615852108861782190c4a120ad0b8e25984a10c462e5c7299057175a0d142218ffd028e2ca206dc60122621b243be862509660b8c62680db17810b8e30091310d921df431284b30b4614cc17186e10c4615dc06d8c47259630aa06dc5a30a6644c436482a101b646d428f84ad0bc1036e2d1853307060e7c1908475087e036c81042e38a4e15c48da8bad0706110c19042a58c9e08fc022901d0412279c70786232262043432886e70dd2191c61e8a65179630d40e086bd07f225b45dd82a51536025c0ef825b04620d145a542a58b4640dc2b884ff068a154211fc2090882474c1c1859b008a0824152864f15622744578810d0ca22c0c171823f0a662b745cf8afe85c7193c15291d304122ac41c389d10ca22c0c5768a2307b640746658a7d03be025c9478e32854b474c1c383d507b60e0c02282090c46194432782a5197e326c4f38acf07f20c847fc84430f0e3052152c64f0c8e18048e9838707aa0f6c2b8839f0706166c294919d008a08241ff849b047e11d4299822d047a1ebc15282e3064227ec13189e3094e2cb43124321821a3abc89842e3887e110c810832118550a96150860117d2293c4f08c5b16722f7c0fe8263028e2f6c15284450e021c143ba86d50d821894171848109b5126e1c383ff0c9e474c1ed85710706205c022901d1996126c23189c1139627b40ef81fd251e3cba231c10d22621ba435e846320ae12b6221899689372fa45278bc9152227840fe81df012e38c21ffc64f23a60f541ed839f0706166c294919d008a0824311884f139a2b141ff823f08ea14cc559822d047a2b2c3d7814704c60a9456387010e5e42ca1ffcabf139a332c53d809707fd0e1e3118577070e191c327917b162d0e1e3118577008a0824300917b0c9e188c5fb8e53109e12cc1c34045808a05d212fc0e904e5036e1a2861701b508e6328864f153504663008cad1a15011680e82090c9e08e41cd87a90986474c1749031021610fc226857104be01142798516808b188c5a88329023e0064022811884bf288c50d8a6b14e20a8443285210e2508e6279825f0b46338c29985ed0c6217ac8648cf7236a11d4962909521c6275468b823884bf16fc12f444190a20c2c1a1c31111e1097e32782090c46110470c825f0a4e40c446783290b8a126c364877d0c4a0d0c6378c8d0c36458a24dc8eb1206342c48e4441a03a12b4104864f04be188c1948441119e202424d85650ace31441a144ad8412193c12f9031203a188c25084b70c4a0ca43b9844120ce23ac89b8903119e202468581df0ace2bdc69e8f5089373d3c6ed82231f5511a62d18272888302040738368882f34b492343e9896a3fc21c3c647070e27ec58b8773021a335a160c2a1060a0fa416043ff8246061470043f9a32a0c1481d877313ce419c1828623226232fa1f4d06920750e1e3238625162e0c1456a436d9cee138a1a7c64f068712b44af43378ca2357a198c101199d098e2298320847f098c027823e8643185c1a78cce854b289c19b82a515610c6e30f82ef09350c4e2af900d0f150aee2f9852b0a5a321a149d0a519350a0e311800114f1097e31185768413188c104422b80023fea104c0011ff606ae0009024831b000464d41218c62331a06bcc590003035c74e800081b318bc64440d780020d340908e650a8a035c2b8812100020a9c16a8e650b3618642d190ad01ae149c10483491d7618bc1fa80d910820a4a06cc4cf18a9035e000834d01ae21c409040d780020d245bf80d903d207b43178121000218641538ebb09ee399429f85f71c1a035c16681ab07d1035e06b8dff0319035e06b8cb9009a16ea06cc001069a000409080d90b46449c95241eb8456) (ReplayFast.packedGroup 6 0x131c25d83470c26000c11b8a2b03ee152c31b84a720ea03fc233815d02e7085c92e40ff89f639e4746842f00320832001c82b0006115a06ec631084a474a02bc57505fe0d248318613068226041a380d101ba0a5c03280e501fe132c091807900ae08dc568817302aa113c0ae90eb081e14420b9c17321d635744db8551120d01e6091842b104a21cc0c285ab00f103fe17f83470682418c30984bb03b203fc11b81da83b30d2483184bb01ba019414b835d0c460b644c2849b1bda0894137417d8a7e1e5206ec2ff0692418c1b4850701ba048c8758535090105ce2cd91d31c1208d40ec4057826a0bec29d805710c5037683182ff06d2141c4c0834713e602d42ba834906820d7431182d90cfe12ec21283c523a605cc866817d130a037411382250442373a0bed06305fe0da42838349095a497205dc0bb105605f2230c46308c22042245c20d1eba0572240c481091515463388655153e2d3c61981df0d9914fe2e3864b0c922ed460c8c2f0e3a288460145359aba21ca292c53121d51096831853b0849119610b90ea884b184c1d28465072a48c20cfc61d084905b60cf816c8983130489445238c92479a28bd22b127513fe47c830d127d138e186893c89830a9c309801f098215cc25844d589aa0d2425a44db91a61d3448344d59a9e192432a89a489a3421c86044b5a3fa23244a2830d11f912ce32c88bc8963083491a90c0895b0be410b44a78c2600a41069050844f3d2c1138da2893726147ac4491868e27ca245ce89044e3582240c221044a3592231c4611b45085e10b8d831b2e364a10bc221042e08946d4445d89220bf217dc48b05f50c5e1a0831681ab35ac06a8e751cc61c3c6b5440196c619245af4319856643d206ec5c701ba121435f840106321a5c34c44019e063bfc1e68d8484df0c643508f251eb237b433b845c839709bc13981cb029107662e681d9080200b429a831688af13ec05d813b1056113475a8e7887e70fcc3f740dd9bea3d7c76a8f091f7e037487c41318bd6345c81f8131199910fe2629062885f184c2f885f5246503fe07f865a847f2cac11f442599f603dc860442390e619240c2441788a629621fbc61d054e366c80c80fd19f615842b3855b22fe18d4886800884f3167c3a3920f04f10e4627c842307220fdc1308424881702a42ce84fd106a3dd40658b4502fe08f407c829d193a2c3c21343ff9a56109a1d9c5e30c7909061d98641048200ba0c4d145081605f20bcc179031241d21fec3730e7d0fe61518c8487d311242ec92c087b7135480643b985220c4455e439d888a1dea131c26302710a9631882a4870f0e8437a436d8c5e1e0a1adc53507f90d0e0f6927c80f31f3403c432f89da3f6c58d43218c8e21ca04bc4b3012d0c76882851a862718c42cf87e085ef468458f42e38c9e061211fc889089e08fa170c13523b50086010901c854b46748e98f070405096e2f5854a847f0bdc24f423988922c2440784e2846f17c42f591ea8413111c87b8203874a0e548cb41f7a05234ec21e41db889213b41b692408313492c08c4179836613dc405412781f6049a0b9c41716110086010814f86924092087c10f005e17d41de849e82930d041254119836613dc94b921a8043082422080210c9e247206dc52906262faa022ce7b062d008602280212311011606d80450942037e821901c81b7011427b86010c4a1dc437680db0b46399408c8149203a43240d9863d10ce323c2f591b50fee351c0ed899520860a845d785c50cea16b42b582e106c207dc045842f031216e42a680de8293036c85580448233080c06dc64f0232011406d901d0c0218943b990670042082450d8a711a4206cc37f84f702fa05045099181068a28b208cc64f0292011408c80db203a06cc30086250ee6082448186470e76419c27b8c4d18562f5c649810b191a05f46088d4a8293180431287730c9e011480e81b320ce00841048a1b0292053c1ad41499a42334208cc04501b640740d986010c4a1dcc39d872d09ee0464327862318b6191c81c845704b630aa08cc2090c02189406d8045203a06cc19084f70ee6193c37f92790dfe419c649810b02fa0504650823681b7166c8548044814b0f6c28a4021808a008405280db09f6042453484aa8213193c1f440db814a011480e802101b6180431287710dda04242d1886705c61f72089c4fb236a044c52d4109823208e2052c045203a008406d82090c464a540d983292172410c70c84a10b8a04643c187dd0536039494b91730c8e08fc47740218c9e008415280a50942011480e80db0542188c8218b9b1ff215c465f8601096230d460a8c2f088607f4290868d0b4e1c3438e40a58c9e0114010901d0292168c06d82a510ce180431287710dda0b8c85287730e5a0a8418e91cb206e0cbc1c191b50be217cc296852721fe1e7c0b98179014a3554084432f8c46194465f832f18290c761a291ca85c717ac8da8995175e171488f89330b7100860a480452156064415280450292168c29491d31716008406d864f0c0218943b9872d0dfe08b41c18727168e0cbc59c42a58292080e6648044814b168c2968863014a43fa0a4c64f054a080c171838701b6188c0a487bb023215c45cd4203854a0114171901d01b60c741018118863b06cc27b86790c0218943b9872d0e76193c1a142a585c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2465387ab00060d242d18527068201dc09180a700f2079c67e81ef008e011422883bd0fda048c17f8ca7015e0bec54b40a78246168c27a80a70c7a4224057c26f085501de2d1817d1666323463783130a8e047c014845e8013017c30e84d500060bfc2b787ab0b460d241a08533001213dc85c81b3215642941a381190176070c2f7826505fa00842b086bb1a8d002602f856f0f56000c1a484d50b460d040048e07099e01dc03c8cfd03de02bc28d83470c3a06d41b280ad04f2072a057ccfd008e159c730815c80f3151c0108ffa80ef168c27a80a7219e18f2004c7ab0b4614cc17f83410c3a13cc18987e1044e17b42f787cd21120f1c03b807908ea16dc2a384791a5a067c20385610cea351c00481d90af646642b590c713ea058c21440798bde44e41258029218101de2f785a31caa0e840f2819f084e1584132800880bf135417f82470aee000c2d184d505fe184c0bb805f2156030473285c70bd617bc03b80d523ce136c2d88d4680ef168c27b8c8f199242e40d983470d6e02ec0e1826505fa152c73d820c80bf0bfc26a81770006168c02f81f501aa00c405783ad00f2040c0fb835109ea109c03b80a31c560342081c0d503ea0eb417f84d502ee02bc1c183d280f3040c02fc2ff09aa05dc09186130c5a128400185a306920d04299803503ce08341a390cd02b605240ee81ef0a7a011c03c863d085e48cc289829f1b1e0da4132805f086e059c21180d282cf22944b3896523ca23da02fc12307020f9402f895312ae258c4aa921109b1017e02f85091a6d05260f385a30a96059c0a485f32332005c860415b82ee13d480b8297211201e201ac5a30a660d0417f81770246184c316824d05b2151c02481ff1cf64114106815b00f218f42898369052a275401a916083ff05dc27a823e83c735dc6b3414983ce168c13691d3029105760ae89608387169405484fd21d105962e48cf8816f0594771816518ee39c201acceb006a02da0b3c5a3047102de28e8ceb1aae059c0e181e30d6a1a7486e8673016e07fa07fcc9501fd01166c7802f155e1f3402242e18be217ac2958234852f0d04053426f864247b211fc079202d07661b281d8814f168c00c81ef0746029c11cd1d321fd08d630f8d8f05c200ba113c5a303de0e9467e41e78b4614b40f3854a844b17c442f8ff6844334b465840ff81fe268a0ecd28124a5044e30f8318807b0e8408940038006188c3d58349218e000e00181d90c3200f417f87ab194e18b442281f5099215bc057803101aa0eb411081f780fe07da110c1d924ea000a0fbc8c109c623da0fac8c511f60c344a041d9807a040e29184da81ab232c4a3830d11fd00f61a4803c808b0acc20b403d9ff6000c1a48581000610fc0918341002615bc0ec803d020603544f5804719e60d1c84381550089035621f8123002615bc1a0906305fe329c30980d50c0a0fb40328b1d078a01e40fa85390a86129c0aa81f70c9222d402f896283ef22c402f895e83eb01e458e8605024614cc866848b0a0a142423041038006004c2b782ff194e040c1f685cd078a232c46288bf11a6416c4674103807a035617f8368807b076400190630ade10fc283851300f20a5c01e87070133048c2118480807b418c28981ad087e0bfc65387070682461c8318507024615bc30982ff05b218f42cd85390a8642b408184a7224a108c2e38e991c02026401e89bf142e2a8406a41d9800613d40ec851883b713d428c41d98b4213d42b7843f20c6141c03c863c82fb12dc8dc41778c261ffa0b9cac116622f445468bd30546284206ec0dd11d9000e0b980ff000505ce328800281bb25bc09191ed016238e445940038006268c32a80dc82bb22fc18888f481ff23f418888c881e714a421840dd936a000e00184b4815f13fc461405788ba48ca018c517117d000e2b7800320c60bfc1a0904120fe27ac29e85450a8e15d4018834906d2421c3028c6307da10c41e080d101ca399c2018d1700ae309c3478155008a43aa02bc63d097645c40be40458a0a4582018c0030aea151c2a2853d13d641fc831904106820bfc16c8349210e01146138031258e42f43a78c61086246bc02b840702ed015e27e8d0d083a209433185b71a3a16bc1e380070cd210ac2ca848504fa0e241c281c701e61022018c0030aea418c17f8349210e151c2a2907f20820d0481a829718c2173424883c12246399c2018030808b421c2ba85450a7a27ac83f90630c2612ec8b883c30ffa430487382b10c7a0c5c0be4031a1d6140c01892de80070bfc02b83470692418c3098341000615d4265804506d2019414d80e5015e03fc0ae8633089e03720aec06502ba43aa07fd0d301fd0576298820d0eba0064014863b024a1a4207fc613156e411434740af89fa16848744045852e015c0d79063000615d426583470692184c0688045258e2d8429c823e808b0d042ba804520c6141c17f81451a1a06bc2e384cb0c2605740b9823715a2152c85e863b01fe02bc00c820d08c903fe0c08125003203fa0b9c48f05f60dfc21e415da0c6141c2ba8e7b01ff08340b940458b3607d48e985290089000e02b83470692418c30984fb0006019414b829b01ca060c87484670c6e03760ae85248007037427d834105fe0d1c1a48369035e03440018633084a08e2001c2ff0682418c1b485070b8e) (ReplayFast.packedGroup 6 0xcac03a86290a76499203ac4711a49017e00f832b0c56017c01d801f20060d5202fc01f065618ac04182c7008e007c19580b900be020c0f881e9015e0b1c03a803b003e0cac05a85290b3618a42fb84550c7a0d541ac80c3019e173405580d509ea09040dd883b0716041c36840d586fa382205cce610c5234e205ac05f00ea020c00f82c703d207c401d832b0c5214f42fb845502520d52057cff708ed020e02f803b003e018657d835480bf00ec00f832b059a017c15d862b0a9618ec28a8de506a9017e00f832b0c56017c16691d3110a0b2400f832b0c5234e42e38e61090a01841a1883b1fe50186442801f00c2470c41d820f017101868e9867f08420e2c057405f859a474c86b805f2002146c603900f0fad017e164801f20ae22441aa403b803e0cac23f821100c200ec04182cd110a017c08d8111022e0aec8db854b053218ec28a883b0169017e01d8083003e0cac030805f110a11fc730801f223102e60dd829901721fa476b40b98532361c0db405f803e0cac7b9801f06560184041803b059a474c82b805f0592470c05c86f706a502e600f851b0de2481463487d6816b1fa47308cc0815f25744ad895512ae257c1ce8950810700ec00f832b00c2020c023847f003e39848e4409984861052041c01f23a62bec05a407595fa07b42f991b48077007c195860d0a76151c01d82c900a60dd407d92571a1d00ee00f832b042201842a385430c1a11fc57d807520ae429404d80af15fa40042fa8083210a403c01d40839e1a2bec024801f0132013c8cc8082814f09fc7a24099803e0262041c0590fd2427c04186a50cae029a05ac05f06a502be00f854715f6150c03a90a50532415c024821108fe01643f480af010624ea057c6a5014e195c48581fd128d029e48e81fd1351020e32b89df177a2ba45948c7d175901d62a380490422007c03a8f0d107637ac7c58f570432016203ac5470092084400f829901061e9403a4083803e0a642a3853b009211fc3068075003e06ec14c8afb00921ac41d283a1248202cc04d8083016e1fa445588a30952229a04cc083081e2232041c8bf118a232c4e3889a80eb20ec3f4805880c3007c390405f819e059202cc8bd006b195c467403198ca1912011c5c703921c6c7ec40038006031c011862f0c6a024c1ab8031003e0bfc3b480bf011a005480d91d1247d00c6001805f0006008c04980bf011a00542ba803100fa48fa018c003004a369a011c003004600d401880011a0100c62b78003233a032468081650001008e01a8003061e15bc01a8003061e467406480c7017e02340418027004600540488025011e0bfc2e48ca32036035414e91e700b2329c2ba81bd006232bc3e78fe91f1a3e8c6f78f051f7a39747938061075609ec10f818704a228ea02cc03500060c3c05f80c9018e328c8ce85c905fe32ac21780091a3233e41ab4035800600d42b7805900bd00d6001802305fe00d400f80750f8a366c26184f3244618f203ac03500060d2417f8025098221e443d4035800600d402fc7970fb60c443cd4035806a000c05f8015203603240638ca3011e0d048ce808d00460bfc6538693024a0d2403a8da500be0d940bd405f80060bfc02f4075817e03242e480c719460054048802503e601d414d8805100620343fc85b51f4500d600180bf002a406c06480c71946024c012808f05fe32ac3c980a7162600d43cb80750f2e008c00a87c5023e46742d18da50c7a1d3c27a80b906221f6a03ac29b03e6085a01ac0030046005405387c5023e032406380bf19460bfc65587930692009c03a901b0aea3ebc3da8797013200d40f187ac813302fc00a901b004a0a6c0f98098814f0d2407f82ff0006032406380bf194632ac02f8093011e1e4c1a484e9004e01d400a901b0aea418c26587830a86261469b87ac80bf02fc00a901b018e0234011808f023e06e43c8400385fe000c153805f015e1da42f682d1014e18d4317863903d202d406b8571003e0fdc6cc83bd0ec20d5a06bc78d096e1ae205ac003014e02bc17f82a705a21da402885710ade035c05a84af216d02d600180a7015e0bfc15382d10ed201443178571003e15bc03c80d7225a06ec2b58299129e16e432381ea815f029c02f800305fe149c7758768814f0bfc001805f20ca01e405386350c6242b43b48051015e035c14c80b481af282c80d40b58c6218bc2e385b70b721a0406b835f0ad6056405a40d78c5e18c431a8a87150216c451a40af8ed201e431a8631215a419423e82d9003e421c47383c9022616bc2db9007104a0dac1da866908660ebc38b827c814f0bfc001805f015e01de832805103d20b84775405f80be000c2b780010c9a017c02c800280bf000c02f82ff0ed2151417f8769054e419408884d10c2618642f1829280bf000c02f81ab00ee029c001407780be0bfc00180af00ee151403c81e90002063429983412476090c079871b0b8e2ab4082840120723bd47f740bb803e035a057c00305fe1da2053c05f01ad01e60f6876880bf000c17f805e80ef000c15382ff05a1017e30982a720ca12c40f487688027079c11282e88013179411b4003800600242ba87aa8013135400183490026431c7fd40038006002417f84d5194e1eac2d185330692017c03b9043217242ac8528065026217b42b382f9152d01de02f82ff09aa)) (q (ReplayFast.packedGroup 6 0x49201ec6330079004e1cd801282e316941c841518892054209ec1010279043e30d810e82a714bc0cd415180560dc2082c2cb038903fe08680a481b3132480a40b1888e323425b8c6f208640f424c4097812e25da052c14714a9008e1a2802314ea11b41a080232266126203dc07b0c661f4203dc0a522f601ec0828e69203a185431983e901b202c400080ff23da0c9c75040d9816200040528c81020a1434091844901b104162eb80a4816315bc05240ab8cae1faa052d11501561f5405286ab069a14cc2cd8756814b02ac05880010f02169c82b834d0c32000c03d84eb0c6610e40f185c1240a239427284e102a2133c0a081710bea0294100832d09a2487c671802102e502c60558781069a0d443ea84eb0c6602c42e086ab0b0e1fba058c4eb01561e041a687570b9210e4272817109d618cc31e87810b9210e47c49057069a1d5c264847f000601ec31592750a863e4c4c7921f1d2102ae03d84eb0156139427081930bce0d4c3228b5d02a61c4491040ab80f602ac67c88a0815713ac3198a3080f71f540f291151d7e033c06281eb06920d1427581b307e61fbc0588e2b1f4e145400085e701560d8c1b28029002e083c0fa807b13d6008408241f58ba20f844f5802100aa0a1c0ca41eb89d618cc67141e5a20a44520f1c439109907460e884c709861cc20ecc2c50586000c150891e83a7000c5a841d18ca2193c26189a0839b26cc2d489ac8397168481b419f9206193c48285750ade07340cf81cb19660d2410888ff11ea23ec23f83ad1f0907362b788ff117232cc0fe88f10692067a0e5c64f0caa241447e81c9897e4a3c65340ef873613cc3d484c300a203ba09ec2eb0279070e0be91c1075a2b0a0dec95712ba0f9c4a8407180e226c20dcc6830e5106de0018434835f25bc8a988b282cf051c0b341ab803e13cc26190790c7904fe89f8ee5027d067e32b88f2832b47b4938418f800611044828d4d123d03ce02180f2831b188c273802080b3011c02c417f832e3d6a0bbc3d52051045e27a802081fb37244c140ef8246047c07e847281c70f5c24684890df1032e0f385751cf5028e0cb81bc801f18e42d180a3001e151c1308426801f17bc2f585e30bda168c0718399258a003a051c5eb10c202a42d180a304e22ddc07789bb001d028e31c85a30a8e109c2f588610146032a01bc0370ad5032e80d800e815302a45a2922f01f2341c66490d4815300144098834800b204c002403d8c6a31ac83b4005800a045c27e80a9019600f40bb817e800b045c27e91a7000a061e2ba801e82ff2d1491780f9015213f42d183fe82ef168c31e83670bda178c2f585ef07de33a416780e3005234ac0c0411781262b32002c0a90b4607b45b58e270fae3dd415d854b022e0e641c9801f0aee00bc205883507d60a7411d800503a2172c8698c9d177e386c180920082cf444437090550dfa27dc3818a268287000c48f40e38a9618dc2fb409980ea050c04c862d0aba16140404099828618b42ae80750a2a334c31d85e501c602642e6851b06ca3312071c5c7042610c204cc14300ea026402a925c813302642a38e6100ea050c316855d0a2a13d427b851b007e038c8c78547243e25420a1c0750a2a13dc28d856f0b9a0d8c90240998a2a18e40bb851a80eb01d428a84eb09ea13dc31c863b1ee6146c3068197202a403c0bb83630d2a15bc0b3834d05ce0bbc0919205093a17244f985290bee3d741be809904e6151c730900b0285059e28d901506c601d47b8414396ca2ad45b3816713b101d628a86390a362d5c03a860d202a00ec0bb8143092901d65ab807482871274229814280eb007c03a417da422254a04ec09d0fd105de8d5850b18f21844015845109320654179813882cf0434069416388de34aa0aec0190ec5056e3528f8a82b306bc06841498036003c3178635212601f201fc03f003e23d47218003121904c627b8ec6807f402c001803f146504a622384bb0c223e7c7f3839502370ce424a411382262ae400f811b16d1046618f803a8227046c5b4905f02260d245724113974a04c45448119022604a45d04131974a044c5d08149174614840988b25023216a42a98a3c8293046c5b4905f02620d2c2d18b25054204640898ba1147a39b437790670dfe0afc39381dd045a448c136829507f504c608d8b69068a417a094ca3d024b0a240fe90a31a15046e32b8ba4823328f4001830315c9044e5d2856f0c9e2e9a088d1791ead041e00a8f3e820b015446841038bee073415c40e381c6336a07fc00306122862079c18302fe03e48a440d7a38e33e202ac2171011013e02a804f21fd035610c82151baa26ec7d240c791da08c449b40b9833a0d4a05ac0fb184e401c1658598814f3d740e74083816a020c46d409d814e027405c821504fe120c6b940b99b3a120c6b8409d813a088c10e8ce0816b0a24142894a814f029c2418eb91d7a35d2055d1252281020e142828d11d500ee00f832b0ade00ea03acf410a3500ee00f803b00c318d43178354807700ec06387fb003e0d4a02fc18f113d0166119825f010100ee00f832b0c56020c01d801f00ea020c030805f003e0a645d48049003e150c2a390a505aa20ec0e9860f00b1020e0308ba900be007c1958053059218a4686877680eb2bf4154835480c3017c2a3801f0076018402f8053003e) (ReplayFast.packedGroup 6 0x418c04a80df00a5025669681230782111c0eb4053816a184401d805309260d8404a40cb9b5604e204ac42b00d22a9c080873280a7002c05a80531656032c01d832305fe418c0cf805f012a0d9c03481dd058a1ba4354816d01a5025600580cb016a184404a845109310256831803b05fe0c8c308805300be02540cd83c10a1e033c24c81990d0e0cfc1b0806900ba44ec10e8cea812b2cac07b809501a7034c100820a81ef067c0e4909d0dd21aa40cc816b028e264c0fe891480a7184401d83230ece0dbc06480530a8e0d84034405382ba014c2c840cb816a1844005803b0646032c02485af1d2603dc70940cb819603f406c819a81fb221474940cb8196037e0409089018a052a065c06b033502d601d832305fe418c4c3819f122618240fe81e5130e418c01d891303fa002c4538323033e042c0868973016a032c1e190291961032e83181130422056a05bc53b248502d60248043010211dc06180e7200a02da054c049110a11ea005c56f001501666f2868e8017002c02c89a90c06418c3c44059801615bc4c3400ba0c615342ba80b501be02a42d180fd0f06016485280cb0015037e05a80df20c6052205ac5750a9a00ec19190630c2204a405a814d18ae046a0a6d04320c61534308814d1df2062424c90630a9e064c0bd418986c600ea05ac57500760d8c05a400b841e002a05ac54d08a2062401d86110bda343422784530bea17c4831812906461c240d380b506ea3bf42a59173209e41d20d3d0630a9a08442288189089e114c8218dfd032708cc0054189819e0f04941414d8bda18e40a6400b801607f4117400b833615340ad806b16563f0c8fc8f8d0f16002c2d881cc8293262c489812511c503f683186310c6618e40a484071f2603f433a414d8076418c0a485e306c6062486140f781ee407c07d41198c723e4c33d40ef888e126206fc03b0646067a01dc03b030e067a03acfdf07a237b201dc03b00ea418c48e40758076405483189268077418c89e803b00e903660a683cb07a20f3c7bf40d7878600b41074075a27a40544d6913d0c9226a201dc17303fa0c0c1088f78806b007481d877320ce0b14148401da04a12ac1a79245000212840c980df01dd000600085750002007401a831f00ea00ea034c069034e088c10e8e868107265c32b8942806b020c01a87688107035c00e862f0106151485240838106035c028801d00021834422862f0a91035e00e800101b2007c81680d722120d4a06bc01d00020364041888501ae01ba041c2d7006b000400e80d9003e40540ee9041006a066c0f682990106151c08c401d8002081c31580010ade007206bc0d7000102e648e83071295015e02b821b1a45015e8e78f78803b000402b8211042e08942ba801d0a8e1d2c2598531038a3d3410c8dd8803b089402b801d000215d4103860d0c5e0fd4265874b0172084465e81bf036e44620dfc56903fe2cac109859b23a60aa440c41b7853234442818661131e137c0df88cf036e0a2c500401d80ae089405c80010aea084410b82070c5e06ec0f482ab055a0aa43a584b3046207b42a381f10532066c0fb83150cfe0814265801d042700048cf816483ef0894103800100ae08442ba81e90e96085c259823103da06ec165808303360a642a382a9067633cc10981f71c9a02dc5958fb9114908c602a82990f3232f416b82db083107a60008575044a015c10882070c1a08c414c8237099600c40f4902d05a622142378055042622fa0f4c0010c1a18bc2a381e903e214f42fb844b089a40ac24b8164846f0894118829900ae00042ba8211042e08dc169888500aa12ca11bc53d07761fec6ca423183da0b3a02bc20700020c7c02b8768844b061c000421f83fa18ac7bc42179de200042ba801f1289015e000831f0ade0a9c306862f03d214f41068056840f000480a83231b7d07fe000860d0c5e467c10340b9817244cc86f41f783fe07dc7d44213931e000c05c81bb003907fe0ff8dc5043e3d9a0ffc21b223907de7bc821d1ba507d61ef888514dd07ce0cb8b9304c6127208cc3c903e6046425f805c83e7372c7a38d111f52000c0f98f6d043e05ca0f9c5670f6d07ae1348ca883cb0a8438541e3804a00540f94075897e01d438641c9926a078c49b86570c9219544918939125e15d40e4819b003e24ac0cf81e5125212942b783490aea066c4958931075a11fc0b98909042206f40fe8f790c563e1a0f2c19f03c624dc49a86570c9219544918939125e18bc2798ce3087e2364484856f02e6049449841e38c9e24d20e2c38f1ef106f61818172833745644b0895f0c92195c4b1893b0ade007c4ad819f02e6066c46e8125069224320cdc95f0cae24ec0cd895d0caa256416088a3003e067c324896300f6255c01f8345062624940b38952833706f4486817312be066c46e915b0cae24ec00f819f024a15bc4ad41bd92be192432b8963069224ea0cdc95f2392066c1a4906a833724342d1915b12be05cc2bc86490caa258c4ac807b1f3606f42b786df12b5064e8ff802080df01540b94035919e01bc4678193006a22f400f832301b2211a0c9c28311a105ce46782b50aea05cc4658073033623040c988c5117e0eb403f8f731185066e039925b24ea234a0c9c8cf056a01cc4678657039222f20b9c8cf0c9e15bc468407780ee149c77541258606))) (q (q (ReplayFast.packedGroup 6 0x2d0c29685a30152011422f834106590056046800d168614b422391df0b4602a4022861f000601e400a874514ea0e6c1748a6925921f048ed837f026a452c08f853d041a012c010845f0046027200ac08d001a2d0c295852d088e477c054861f0006476c09a803709f200541138234802b168c00a810716da2edc2a08074806f338c006c00d0c7229a40548576801b032c25b863914d217ac42f800f0c6602a404680450c3e000c223847d0a9a42242e2800d080e0ddc7279145093d003600185c50c6a0b6433a82ef05da003422d85af0b7209dc01b8667102a079c1e3824b0266071c2db40378006171417685af0cea00342dc827705de116c04582d908562bf4078832d06c600dc87e910b085a19f2065c63914d217ac42f8003088e01f417788d480fb1714505807c8153111c25d80a9072a0e6c06586930ade0c6c17786ea8197168c05484bb011a2d0c2a08b6d041102a625d808d1a9229bc31c869301522d0a046c5f3054e0acc046885f01963e7c25d811f14dd032e710808d0b462ccc065836d1935032e04685f310be2ccc15982a7008a111c08f8a6f08f232dc1a48794812b0afc481408d856617bc04a808d0405025615882af008a168c2a390fe812711ac671404581960254159859f012601143188783023d032e02280950b3e17cc41e4045812a01142f9885e815f164c8fa8596811f010c12f807c808b0a9404a82b3056217cc04780cb233a0114057838d148502be04a85f305620acc04780cb191a0abc017817102a2034c05784bb193615dc17a80da81a7025415986310405032e2cf844709f639e40c08e4704c2165a05bc2bf033d023e04a82b305620abc2f986310c3e111c047802f016e04dc4708761021e12e41b78b091cf22b5a05bc09505660abc2cf86310f060552054d145203d027601081bb065a06847bc8f191e1e363478d8e250432103452340958c6214a45a14093812618c42238fb5054e3ba4000859f022a054a049c001191a46a48948b8281230c7c05d40758126023490f898f108501ae1a4857516fd01761b9910080a7113c1a48b750e1a1e1c1a2854f033a0ed41db89c518da04e4201858b066100ee2b7803b00d605cc005847d20c615d441d80530336245c02e899c80a7418c005817300d600ec2ba847d1076014c32a895f135201760fe83ad1f1602dc7f24053a0c615d448c80530076002c831865512be2bc47738aec8077017401d89db0aea002c23e84fb0152112c04a819a80bb00ec831800b08fa13ec09f83df0ade150c0bb805d0f0500ee04880d90122151c2ba803b064608840cd807519f2142c73040758076066c191832f00d6002c23e898500ea32d204ac56f0195024601d8323001611f404a80911a5a02742b785750336032e1e18e60813b15d4442409188f611dc31d8090812b00ec1b0809d0ade025205bc5670421027601d83df02e618a4005847d20c615d405b809d0ade40a205bcee5227e04f405b40918be2152a035d28f0075014e01d8323033e128c029405d8cf6116c241866880a715d402e80910196014c0b9800b08fa00ec1919063107601ac069856f01be3a3c8c691c102fa0eb40fe8f5501ae3cda06fc1df113a3a7c11182151ad22dc474a40d38ade032c02e800b08fa00ec029883b012201ac70c81730646418c108819b07da0f14088815b03be086444e8d6880d7002c23e803b064641fc2b783c301be002c23e803b064641fc2b783c320c61edc02381730a8e03ba02ec5750196034c06c8fe30122014c005847d20c615bc2a387b700ba099403580df8372066a035c8cd23610176005847d007620ec0b98323033603bc23f80df00d6087402e40ef9076066c4e78d690386378a06fc47d130a37c206cc575008d034e2d2803b01a608cc1b0827281a73f8c029800b08fa418c2b785751076034c1088173001611f44c2879c81a705cc005847d0076418c89b847f04220d8404e409180a60242065c05300760c8c0488122816b29540e44091801611f404885751075014e01d832300a602d40ae838700a247fa05ac4f9074211ea048cd0d0aea0462029cd0d0bda2e12014c0ff125d002e0b9856f0aea002c01d832320c602d4029810b012a00a4023854714de47040be918d03fa01aa014c0290216184483180910196298c5378b8f018604e408080fc8197024404a803b00520c8c83191c102fa46340958611007608cc17f81fd0c1216bc55382dd08a6040437985f70d66147c2aa853b07520362048c61100760c8c17f906301de47040cf918b03fa0a8430480910ea219bc16f409180760c8c30880ef2382418c0148233012a067c8c581fd02fa02442d1901f030a152c7be90ef0d8a056a048c03b0052042c19190630122470444e819f231604940c2409194de33d43d1402980760d84234861100760c8c83180d3045a00a4077889d033e077c04886e71a16462a048c1c117b20612014c03b154e418c01d83230c22034c065854f012200a400b802b020234a429482b68197032c553802908a60924318826681a7184401d832320c6037c2a780f701962a9c085861101a603f622980b714dd032e2fa81012342032c24a40f79eca0cfa06fc61100760c8c07780d3913a067c0ef818505123d1a04ad0630421014e8318211016a014c24e86110076201c24a4053816a1844005803b0646) (ReplayFast.packedGroup 6 0x18bc17b85b280e301c44814097a32a19443278ea713ce0c1404b895e80ff0004199807e80a7000419b4039816e00e42a292c6807302dc059807b0c46014c26684d3089e0d141a48617000218bc29e81030071014e00080b30246188c02980b907723a8c03b8328817302cc03d80b880a701ec3118d4100a642c205cc0010ca23a9c42a8976816f008427781ca816718bc059867f004102ce68d84ed19ca000431785450a8e1e0c8b48b0881630cdc03cc00100f240ea057c03f02e5008e929824b003202b40114091807e4162003c69f000d014602880010c5e34fa03fc19f04ea0fc203ed07f13d6116203bc14f203901062d08f3c800f001c05e402d83360046048802d0022000c4c780470ed10046008802d8176151c8ec401180ee006c153801f00064224008807d00fe1dfa008c00706f20ddc1b5801b0056009c01682a700020bc417682ef0efe048431a83d90cc6116c2d790bf1a2e3fd4837824b078e16e42db828f01ea071c166842b18ce01042b590fd0cfa00440b0812e8153038c1df40778122000403b8081008e46f203bc0030b8a007c00080a907860f0406480cf00ee40b41ab40a98006171435182a7205e15642b3905119f60674249813a80ff184c2b1857680eb043439a82c2807f01fc0cf803f0616004c0c38075016100fe01f8143014b193c0e9403f81620004001803f014a2c5c05c803b09920782052c0b3016100fe00180b1000202bc001807f015200fc01d84c90c92195405240af8cae1924571407f862201fa054c0b7015e18fc0548cb2816f0f24059c01f015e000c32480b8815f000c05780b1877201fc0cf40af80022482052c19f00022c1a03fc0a5000602a417f856f015e00fc3178303123202c44228ca71222244c1d6807f0fa2243a058c003045d02be17f80a9202a0c0c00184c9045d02a6181800312420c0c001812c814b0c0c0a1409d8c56263a04ad0b51eba092a049c99b0002067c01d899b0ade0d244c988c7122a08440de821e811f131401d408d8c5600ea044c089132d01e6328877320ce01e2045c003060a2bfa044c0890c9e004a044c65712ae250c01d84c90caa2642042c81b0109021e720828104a63d0a042ce1906d1018e1a58295233a018c06685e50c8901e60cf85d3016d01c61fc809480cf19440fc40138e62021411580670112022c0438071002623b40d7807923da048c06e8195018a02cc072840500323a6c7458245049e3a5a03cc08b0112004c0d78085010e01c44cc896f116626c47f5894d136a01e42ed84110e4641547fe8649028e02344dc4079936a004c47680850112021c0388999011622cc4b789b11fd6253403c838308261c8c32486ad137232441a280c680f326d40458089002606bc042808700e226644b78feb129a08ac0cf8b33131a423c22284110e4a3ecc1a4891e80270214044808700e2019c3ed801300f102361a281c8802713cc2d1801319c643242f5867510be023a03cc0871332022c459822b033e47b40c780a500f20722045cfeb0b022532044d2751ff5021e03d8ffa80cf26d4043808b0dc21bf404489b5045602342d186491372019c73291ec811b08ac0cf82a3010a26c487288ec81170774115819f011607240c790828117021c2a286350456323c85284f323d9021e0ee822b033e021c37281d8810f08ac04385a3031e01e404581c8801f003c3e8408b8456067c2998999136a029432488b31cca26e2043c9b5010e02260e48feb129a19247f0408791da1b3c04289b1136a077412b828911a102166f389a3010e02142cd863104561f4431e81af199613cc0ca4087810a22cc03c81c90b3608ac0cf818f062614cc4bf8167133102164da82c1232101e67f5894d068a3fea025c1d1072d011632789030bf648a201bc41b22e6060c07c8162800f012c03c886d006e000441180070ca2096443b80671cca216c02287f080f3001c01b807b0096194443b404b8c9e001e003804b0f4d01d6000864c8097195c3e94045810e022c0428738807b01ec71740378fbe19243e94007806e011401d84c9098a007c03c81b309ee03cc025808b011242ac03a8635000e16dc33a8c75007901e601b80450076132400f8079033e00ec25082590a661e3c43e87bc80f300dc022803b098a1eca025c04b00eb0964852404b8112001c84085b6808b096401b8087011614cc43780450d8201d426e885d088a13cc0d58869076602c2022c88f008a222c04580890e0a1d6c03c8a29106e0d1444b40458096096431880450fe600dc043808b010a18f429984f310de1ce442e4079810e022419a4075806e021c04586c113ee14cc437404b904e000444b8649111d01162c08037806e1f0c3ec80450002012a022c03b0942021c3de80450f6612ec26387b903361114280912f0e7a1b5c243856f02d101160cf808b010e27dc3a186cb0bba37943d04037806e0112025c64b0fbd01163e18655112a192c43b40378f8600dc00087e6806f0964963878f0c66448401b810d0f6500de043808502d61a9c37e85dd068a1e82011d14704e50056016859f0a6e08f4057400d801a005401185a316da011409a8203006d0116046800d1686407c04980150046168c01bc0a919f9008e046800d04a9005600a84470c3e29d41cd84b90f82008c2e7849880470e6c3e092b314ea1d1400a808d001a)) (q (ReplayFast.packedGroup 6 0x261e491ab0d0a048c3c5856f1a7202bc75091e30f0a43ba001c4bf0792000c2b783c2800712fc28c84f50c7220bc262837906f61dfc68c833b0c5615bc68f801b07921a141e280d7018a02b40b980af0a3a00ba000c03d00120f7425f80030c1a1314264807b000218bc2b79029004200541a28581229a048c3e88741009d005603d803d098a183400184bf0ade008400483dd0002007419282990045002601e80af0992066c25f860d001202742b780308013020402380c50ade474c0b24003807a18ac001835119f200f425f8557001220ac29d8014800700f425f860d19f20d24262801d00f618bc001862b07ba151c14c806f0ac2122a001c62f0002183401e84c9098a12fc67c8003007e46ac0cd807b013a013400a82e70bee422400b8458802b00f42648003033612fc3068cf923560274021801d069a0004262862f1d4241040328053002a2274283882e80a71a2421790ae809b00f42648003033612fc67c91ab234a027201fc19b18ae03ec6a28d2b2292027200ec01d007b15d402640359cc20f8c0cd401d803a132402384bf099200d42b7847e806b0074264819b015e151c04e401d807a007407581db007e12fc26284c9007a007407280eb018a030c0008053235a1a141df802b18ae00d427b809e806b02bc03d81570c5600d2029c03f0992066c000803d003a02bc25f84c501d218bc04e8e7b208a058c2b780c1041a013e057819b013a18ac7508f4d1ef23b840e180d4807f00f436c801d807a007401d829c803b00f430684c9098a066c01f863b09ea33e40298f210876020405783eb217602741a2801d1cf6013a029c63b16da440488480d080a302bc04e403f8e9e146201ec07b0c1a18bc029826b00a23e2401e8515098a015479080950a320d1401f405580a60144135803d0cbe146201ec05300a2145402991bb015e014c135807b001e01540d88cf9067a00f431580579fa23bec26b8fcc80ab015402980ec807b163c01e40558992131402980511f1209ac03d860d0c5e01242d18c8f23a60252029c0530c7613d427b84f304da038402a8057007601746388001033e05cc03480ab03090176000812280af15cc026405580a613cc27b84f50ade00040578123097e038403d860d0c5e122c315803900aa3b82029c62f202e14542648043098a3e240298e7b0ade0834315806e80a7066c057809d08fe18ac2b3806e80a318ec139404d813233e2025c61f23d217da014c029204900de85281b3006d003e041804d0026003c025404d932e1924049404b8c8e266a022c97710aa067a020c2e323d900fe31781971c22028a01cc62b1d4100d636d802fa43e2292014c00f2039008631781d5041d00661a2801906c600ec28383490422317401040238a8e01ba00cc19719f20d242e18c5d06c600640738561004305cc01f80571f5100660688da52439005672080871ada3922007c623002a0064007917b0aed006603b801919ca05d41a28053022d0076000862f074d00561a48345002a007400c8ce502ea019c08b4015802a003c0ba84bd0a35003e00c862f02ea030400785a3036a0d241a28c5d0045005600c8ce502ea045c0f784f30c5e030400785a3007200048ce8345069200a428981ad036a0084866805d024644dc8798015220100a61a4862300020ca400c8ce502ea045c1b4829504ba018a010d19d02ea1d6418e4019869200841a29275007200644388001006a00bc059904b00820f2404483b90002188c32889e7197e00a4753404180420d1400c8039006a00bc059904b0002008493a8871012d00be010927510e200041f691350afd00661a48345003245ec0c64019a2f61cdc00083b9006a00848ce802f0c5e00e400c80a707fa00048bd81dd1d4e000432788cf00e20fe436486e30efa40ec92c80911db10066017852922f6008401a862f003221c400086230aee458c025402f80424674022802f09f23fdc0268040805f14a401a803900ea14a40108871000218bc01a85a1024e01148bd820f03ba163401c809b233a0ff4229802f009a01443118329031e3de40c8807318e6017a028c623000212840c78078808b14a401a80010c5e27c42fb402180a2011420f801d068a0d24010806783ba029405b404580a200e41a283490042077401a862f00ce031406782e502f2011402981f30a261c1a033c051068a0d2438f910500a20d141a4802100a70774000851b09420ee405b404580020ccc0224051807201441a2802118c2000483f926903ba01ac029807d079202242b88067088619444bb4051868a008400081dd006a01ac058800113d6078c31784a1003a111c0e7805122a211da035c021068a0774001807f00d6042203ac00113d618bc03a407d9a8201fa033c02103ba188c753896b232a0e7c0334075814e01f455d4035817200d2022c01d0c9e240c1fc80450176022c182807515e10116481801d008a09d44eb40b98b0202e201ac0bd0042077405c86170bce000406384f30a8e11e408580a50069031e05e86170c4600040c7802103ba000400e82e3008902f631787d1017102ee481830513a102e61a280b90c2a06346308643224502e630c8001066e000401c86170c2a186400e85f90c4a1dc431186510c9e3a9c4b5919500ce47846dc8c14802b00541ad802e816f000481d87730c9e419c03840b38002) (q (ReplayFast.packedGroup 5 0xc00a800b000e00140c24007802600ec00a80af0006002c0918038800b000c00a800b002e0042001c0130006006400181b31aba000c0d9856c800700341b480030452001c0578004800f00540058130800b0da4001800d04520014341815f06ba001c6ec8f1d1ca200cc15e8ec50026002c01d84cb0a8e0022003c01306d2000c0068229000a1a0c0af803b002a002c1ae8dd91e3a016c00d84cb1d8e151c007801d091e0f6c600856f1fa23b1490f8fcd1ef225a40c5842d034607ec003400d80260014001800b003e02bc0068e7b0ade0834011400d801a007c0104023a5ba05ca010c013015e05cc2b785a30eba4b7200fc005010900361b4907d00260da40018005214e0054005803b001a41148ee83b100b1003600980230ade0da400283ed214e0054005800d0a9618ec0c180af18ae0f0400e400d802600ec1b483ed000a17cc29580a900490026247801c800b15d4009400380260da400f8005000600246f2802702820a6c05780210019009e1b48005209a0a6a001c0031bca00141b4801f07da0a6c30280af13ca00340a08021821602d2001c01309fa005401080031ffd007e0cf8015830e004a008c6550089002e009803b0c56004c01d84c7015e002c02485c50349002e009803b001601943158011011e05fc1b4400b8026007c00a856f007618ac00884c7001602bc00e8685078a0f0c067802b22be015a00fc0130076131c005856f003e004469683c30c560096057801c8023004c01d84c709f63e4c057862b004e15bc012800b003a0f141e18bab00220da43ee83ec8023004c00584c7003a1a140084027802613ec01d84c70041009600984fb0076131c2a1863d0c5600860578f930b890046233816f00ae0042006c0c5017e0084050400b8026184425d856f004a002c5378c510ece0e941ca854701923082005c0250ade15d430884bb00160034223811d022a31440308bb70bee0aac0828027195d009625d800b23f6003600985750976002c01681f5001a2ccc7cf8221006a142c67c8856801b004c25d857503ea15bc930800d00160a6422383a5072a14ec2a38145232e0094657804b18f1008e31b825a803b3f046ec801d1f8d00860d48158802f005c0048012802f005c00f80210082000421140218216004c0d990ed09ee00247c980af011a17141b4863d01ca07aa00bc08f0025004600b8010803b0f340cd401b80da066a007c4f1001d005e276800e801711f400540138052004a00acb09001d0046270800e800700ec0cd863b0c6e023c0d9803701e6000a004c4c90075000e028862b0a3218e44178627097e13141e480010006002400f801106a9) (ReplayFast.packedGroup 1 0xa000400189a10cb2001a000c0010025000e0018892800f000c4a540058c9a000e009803b0c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30416 : (runProg 6 (evenMask 217) (s30416,get4 s30416 0) p30416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h40 h64 h76 h84 h87 h94 h95 h104 h111 h114 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s30416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4171 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5058 u84 84),Z940,Z940⟩,⟨Z1919,Z5795,Z1919,Z1919⟩,⟨(R u57 Z3022 57),(R (R Z6896 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4700 u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1182,Z5242,Z1182,Z1182⟩,⟨Z2196,Z6056,Z2196,Z2196⟩,⟨Z3378,Z7076,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4795 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1395,Z5486,Z1395,Z1395⟩,⟨Z2402,Z6412,Z2402,Z2402⟩,⟨Z3593,(R (R Z7378 u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4867 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z6771,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3868,(R (R Z7607 u40 40) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4300,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z5098 u84 84),Z981,Z981⟩,⟨(R Z1973 u104 104),Z5831,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3069,Z6933,Z3069,Z3069⟩⟩,⟨⟨Z288,(R (R Z4738 u12 12) u76 76),Z288,Z288⟩,⟨(R u57 Z1239 57),(R Z5304 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z6152 u40 40) u104 104),Z2242,Z2242⟩,⟨Z3443,(R (R Z7132 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4812 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1427,Z5519,Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,(R (R Z7469 u40 40) u104 104),Z3666,Z3666⟩⟩,⟨⟨Z774,(R (R (R Z4886 u12 12) u76 76) u120 120),Z774,Z774⟩,⟨(R u114 Z1755 114),Z5675,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6802,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨(R (R Z3995 u12 12) u76 76),(R (R Z7678 u40 40) u104 104),(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R (R Z5135 u84 84) u120 120),Z1067,Z1067⟩,⟨(R u57 Z2086 57),(R Z5863 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),Z6972,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5371,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2276,Z6240,Z2276,Z2276⟩,⟨Z3505,Z7249,Z3505,Z3505⟩⟩,⟨⟨Z599,(R (R Z4829 u12 12) u76 76),Z599,Z599⟩,⟨(R u95 Z1580 95),Z5558,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u114 Z2596 114),(R Z6664 u111 111),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3739,Z7508,Z3739,Z3739⟩⟩,⟨⟨Z811,(R (R Z4918 u84 84) u120 120),Z811,Z811⟩,⟨Z1814,(R Z5702 u120 120),Z1814,Z1814⟩,⟨Z2865,Z6825,Z2865,Z2865⟩,⟨(R (R Z4022 u12 12) u76 76),(R (R Z7743 u40 40) u104 104),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4594,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5170 u84 84),Z1108,Z1108⟩,⟨(R Z2160 u58 58),Z5984,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3321,(R (R Z7048 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4774 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u31 31),(R Z5440 u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2342 u111 111),Z6324,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3563,Z7301,Z3563,Z3563⟩⟩,⟨⟨Z653,(R (R Z4847 u12 12) u76 76),Z653,Z653⟩,⟨(R u95 Z1637 95),(R Z5585 u120 120),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u116 Z2646 116),Z6734,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3827,Z7567,Z3827,Z3827⟩⟩,⟨⟨Z885,(R Z5018 u120 120),Z885,Z885⟩,⟨(R u116 Z1864 116),Z5766,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6864 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4060,(R Z7812 u111 111),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4180 u84 84) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,(R Z5063 u84 84),Z958,Z958⟩,⟨Z1923,(R Z5808 u120 120),Z1923,Z1923⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4712 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,Z5249,Z1195,Z1195⟩,⟨Z2217,Z6080,Z2217,Z2217⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩,⟨⟨Z436,(R (R Z4799 u12 12) u76 76),Z436,Z436⟩,⟨Z1401,Z5499,Z1401,Z1401⟩,⟨Z2413,(R Z6440 u111 111),Z2413,Z2413⟩,⟨Z3613,(R Z7396 u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4872 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1727,Z5645,Z1727,Z1727⟩,⟨Z2749,Z6780,Z2749,Z2749⟩,⟨(R Z3903 u84 84),Z7617,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u52 52),(R Z5110 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1977,(R Z5835 u120 120),Z1977,Z1977⟩,⟨(R u116 Z3106 116),Z6939,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z293,(R (R Z4743 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 Z1268 121),(R Z5310 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,Z6180,Z2247,Z2247⟩,⟨Z3456,(R (R Z7158 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4816 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5529 u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6532,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3677,(R Z7483 u111 111),Z3677,Z3677⟩⟩,⟨⟨Z787,(R (R (R Z4895 u12 12) u76 76) u120 120),Z787,Z787⟩,⟨Z1765,Z5679,Z1765,Z1765⟩,⟨Z2826,Z6807,Z2826,Z2826⟩,⟨(R (R Z4000 u12 12) u76 76),(R (R Z7692 u40 40) u104 104),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4486,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,(R Z5148 u84 84),Z1074,Z1074⟩,⟨(R u121 Z2115 121),Z5868,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6982,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1317,Z5390,Z1317,Z1317⟩,⟨Z2285,Z6256,Z2285,Z2285⟩,⟨Z3521,Z7256,Z3521,Z3521⟩⟩,⟨⟨Z618,(R (R Z4834 u12 12) u76 76),Z618,Z618⟩,⟨(R u95 Z1586 95),Z5565,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u114 Z2605 114),(R Z6708 u111 111),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3763,Z7518,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),Z4933,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5714 u120 120),Z1818,Z1818⟩,⟨(R (R Z2874 u87 87) u120 120),Z6833,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7750,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5183 u84 84),Z1118,Z1118⟩,⟨Z2171,Z6004,Z2171,Z2171⟩,⟨Z3325,Z7058,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4780 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R Z5451 u120 120),Z1369,Z1369⟩,⟨(R Z2347 u111 111),Z6348,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3569,Z7312,Z3569,Z3569⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4854 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5589,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2651,Z6744,Z2651,Z2651⟩,⟨Z3837,Z7581,Z3837,Z3837⟩⟩,⟨⟨(R u114 Z899 114),Z5040,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1893,(R Z5780 u120 120),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6870,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4096,(R (R Z7826 u40 40) u104 104),Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5069 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5815 u120 120),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z6920,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4724 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1205,(R Z5274 u120 120),Z1205,Z1205⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨Z3415,Z7096,Z3415,Z3415⟩⟩,⟨⟨Z472,(R (R Z4803 u12 12) u76 76),Z472,Z472⟩,⟨Z1409,Z5504,Z1409,Z1409⟩,⟨Z2461,Z6464,Z2461,Z2461⟩,⟨Z3644,Z7407,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4876 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5650 u120 120),Z1743,Z1743⟩,⟨Z2766,(R (R Z6788 u40 40) u104 104),Z2766,Z2766⟩,⟨(R (R Z3976 u12 12) u76 76),Z7633,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4376,Z35,Z35⟩,⟨Z1032,(R Z5114 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6946,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z297,(R (R (R Z4748 u12 12) u76 76) u120 120),Z297,Z297⟩,⟨(R u121 Z1276 121),(R Z5324 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6196,Z2254,Z2254⟩,⟨Z3471,Z7177,Z3471,Z3471⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4821 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5540,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2547 121),Z6556,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z7494,Z3712,Z3712⟩⟩,⟨⟨Z799,(R (R Z4899 u12 12) u76 76),Z799,Z799⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨Z2830,Z6812,Z2830,Z2830⟩,⟨(R (R Z4010 u12 12) u76 76),(R (R Z7707 u40 40) u104 104),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4543 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5155 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z5872 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6996 u40 40) u104 104),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5409 u120 120),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2293 u76 76),(R (R Z6276 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3531,(R Z7275 u111 111),Z3531,Z3531⟩⟩,⟨⟨Z632,(R (R Z4838 u12 12) u76 76),Z632,Z632⟩,⟨(R u95 Z1598 95),Z5577,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R Z2634 u52 52),Z6717,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3792,(R Z7528 u111 111),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z849 65),(R Z4963 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,Z5745,Z1833,Z1833⟩,⟨(R u64 Z2887 64),Z6838,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R (R Z4038 u12 12) u76 76) u120 120),(R (R (R Z7760 u40 40) u104 104) u111 111),(R (R (R Z4038 u12 12) u76 76) u120 120),(R (R (R Z4038 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4644,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u94 94),(R (R Z5187 u84 84) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,(R Z6020 u111 111),Z2180,Z2180⟩,⟨Z3351,(R (R Z7063 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4784 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1374 95),(R Z5470 u120 120),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u126 Z2384 126),Z6364,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,(R Z7329 u111 111),Z3575,Z3575⟩⟩,⟨⟨Z680,(R (R Z4858 u12 12) u76 76),Z680,Z680⟩,⟨(R u65 Z1692 65),Z5612,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u114 Z2695 114) 116),Z6750,(R u116 (R u114 Z2695 114) 116),(R u116 (R u114 Z2695 114) 116)⟩,⟨Z3858,Z7587,Z3858,Z3858⟩⟩,⟨⟨(R u114 Z910 114),Z5050,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1898,Z5785,Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z6878 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4111 u120 120),(R (R (R Z7843 u40 40) u104 104) u111 111),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5081 u84 84),Z973,Z973⟩,⟨Z1968,Z5822,Z1968,Z1968⟩,⟨(R u121 Z3057 121),Z6926,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z268,Z4732,Z268,Z268⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5289 u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2238 u111 111),Z6120,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3425,(R (R Z7113 u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z484,(R (R Z4808 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1419 u12 12),Z5511,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6484 u111 111),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3651,Z7445,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4881 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1750 114),Z5665,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2771,Z6796,Z2771,Z2771⟩,⟨(R (R Z3984 u12 12) u76 76),(R (R Z7647 u40 40) u104 104),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4416,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R Z5125 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z5849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),(R (R Z6954 u40 40) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1282,Z5354,Z1282,Z1282⟩,⟨Z2270,(R (R Z6216 u40 40) u104 104),Z2270,Z2270⟩,⟨Z3493,Z7204,Z3493,Z3493⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4825 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1484 95),(R Z5548 u120 120),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u116 (R u114 Z2587 114) 116),(R (R Z6636 u40 40) u104 104),(R u116 (R u114 Z2587 114) 116),(R u116 (R u114 Z2587 114) 116)⟩,⟨Z3733,(R Z7498 u111 111),Z3733,Z3733⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4903 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1799,Z5692,Z1799,Z1799⟩,⟨Z2839,Z6817,Z2839,Z2839⟩,⟨(R (R Z4015 u12 12) u76 76),(R (R Z7718 u40 40) u104 104),(R (R Z4015 u12 12) u76 76),(R (R Z4015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4571,Z88,Z88⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5164 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2131,Z5968,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7017 u40 40) u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4770 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5421,Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6300,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,Z7294,Z3546,Z3546⟩⟩,⟨⟨Z649,(R (R Z4842 u12 12) u76 76),Z649,Z649⟩,⟨(R u95 (R Z1604 u87 87) 95),(R Z5581 u120 120),(R u95 (R Z1604 u87 87) 95),(R u95 (R Z1604 u87 87) 95)⟩,⟨(R u116 Z2642 116),(R (R Z6726 u40 40) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,(R (R (R Z7558 u40 40) u104 104) u111 111),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z856 65),Z4979,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),Z5754,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2941 57),(R (R Z6843 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4043 u12 12) u76 76),(R Z7767 u111 111),(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4664 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5191 u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z6040,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4789 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1384 95),Z5479,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 Z2391 126),(R Z6392 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3583,(R Z7350 u111 111),Z3583,Z3583⟩⟩,⟨⟨Z696,(R (R Z4863 u12 12) u76 76),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5622 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,Z6757,Z2719,Z2719⟩,⟨Z3862,(R (R Z7592 u40 40) u104 104),Z3862,Z3862⟩⟩,⟨⟨Z922,(R Z5054 u120 120),Z922,Z922⟩,⟨Z1905,Z5791,Z1905,Z1905⟩,⟨Z3018,Z6888,Z3018,Z3018⟩,(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4172 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5060 u84 84),Z941,Z941⟩,⟨Z1920,(R Z5799 u120 120),Z1920,Z1920⟩,⟨(R u57 Z3030 57),Z6897,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z194,Z4703,Z194,Z194⟩,⟨Z1187,(R Z5244 u120 120),Z1187,Z1187⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨Z3382,(R (R Z7077 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R Z5491 u120 120),Z1396,Z1396⟩,⟨Z2404,Z6424,Z2404,Z2404⟩,⟨Z3594,(R Z7380 u111 111),Z3594,Z3594⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4868 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6774 u40 40) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,Z7608,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4303 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R Z5099 u84 84) u120 120),Z982,Z982⟩,⟨(R Z1974 u104 104),(R Z5832 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨Z289,(R (R Z4739 u12 12) u76 76),Z289,Z289⟩,⟨(R u57 Z1242 57),Z5305,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z6160 u111 111),Z2243,Z2243⟩,⟨Z3445,Z7133,Z3445,Z3445⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4813 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1433,Z5520,Z1433,Z1433⟩,⟨(R u57 Z2521 57),Z6512,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3671,(R (R Z7479 u40 40) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4887 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u114 Z1757 114),Z5676,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6803 u111 111),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨(R (R Z3996 u12 12) u76 76),(R (R Z7681 u40 40) u104 104),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u87 87),(R Z5144 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u95 Z3255 95),Z6976,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5375,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2279,Z6244,Z2279,Z2279⟩,⟨Z3512,Z7250,Z3512,Z3512⟩⟩,⟨⟨Z605,(R (R Z4830 u12 12) u76 76),Z605,Z605⟩,⟨(R u95 Z1582 95),Z5559,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u116 (R u114 Z2598 114) 116),Z6672,(R u116 (R u114 Z2598 114) 116),(R u116 (R u114 Z2598 114) 116)⟩,⟨Z3741,Z7512,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),(R Z4919 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨Z2868,Z6829,Z2868,Z2868⟩,⟨(R (R Z4023 u12 12) u76 76),Z7744,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4603,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R Z5171 u84 84),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),Z5988,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7052,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4775 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1365,Z5442,Z1365,Z1365⟩,⟨(R Z2344 u111 111),Z6328,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3564,(R (R Z7302 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z654,(R (R Z4848 u12 12) u76 76),Z654,Z654⟩,⟨(R u95 Z1638 95),Z5586,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u116 Z2647 116),Z6735,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3830,Z7568,Z3830,Z3830⟩⟩,⟨⟨(R Z887 u50 50),(R Z5026 u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1866 u104 104),(R Z5771 u120 120),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2954 121),Z6865,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4072,(R (R Z7818 u40 40) u104 104),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4184 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5065 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5265 u120 120),Z1197,Z1197⟩,⟨Z2219,(R (R Z6084 u40 40) u104 104),Z2219,Z2219⟩,⟨Z3388,Z7089,Z3388,Z3388⟩⟩,⟨⟨Z440,(R (R Z4800 u12 12) u76 76),Z440,Z440⟩,⟨Z1403,(R Z5500 u120 120),Z1403,Z1403⟩,⟨Z2417,Z6448,Z2417,Z2417⟩,⟨Z3620,Z7398,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,(R Z5647 u120 120),Z1734,Z1734⟩,⟨Z2757,Z6782,Z2757,Z2757⟩,⟨Z3955,(R (R Z7623 u40 40) u104 104),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4358 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z994 u52 52),(R Z5111 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1990 7),(R Z5836 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3117 116),Z6940,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z294,(R (R Z4744 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1270 121),(R Z5311 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6184,Z2248,Z2248⟩,⟨Z3458,(R (R Z7163 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z493,(R (R Z4817 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),Z5537,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6544,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3707,Z7489,Z3707,Z3707⟩⟩,⟨⟨Z788,(R (R Z4896 u12 12) u76 76),Z788,Z788⟩,⟨Z1771,Z5680,Z1771,Z1771⟩,⟨Z2827,Z6808,Z2827,Z2827⟩,⟨(R (R Z4002 u12 12) u76 76),Z7693,(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),(R Z5149 u84 84),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2117 121),(R Z5869 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6986,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z5394 u120 120),Z1322,Z1322⟩,⟨(R Z2290 u76 76),Z6264,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3524,(R (R Z7267 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z621,(R (R (R Z4835 u12 12) u76 76) u120 120),Z621,Z621⟩,⟨(R u95 Z1589 95),(R Z5569 u120 120),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6713,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3786,(R Z7519 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z843 65),(R Z4934 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5735 u120 120),Z1820,Z1820⟩,⟨(R (R Z2875 u87 87) u120 120),(R (R Z6834 u40 40) u104 104),(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,⟨(R (R Z4034 u12 12) u76 76),Z7753,(R (R Z4034 u12 12) u76 76),(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R Z5184 u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,Z6008,Z2173,Z2173⟩,⟨Z3326,Z7060,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u126 Z2377 126),Z6352,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,Z7320,Z3570,Z3570⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4855 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,(R Z5595 u120 120),Z1659,Z1659⟩,⟨Z2658,Z6747,Z2658,Z2658⟩,⟨Z3840,Z7582,Z3840,Z3840⟩⟩,⟨⟨Z907,Z5047,Z907,Z907⟩,⟨Z1894,Z5782,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R (R Z6874 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4103,(R Z7831 u111 111),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R (R Z5070 u84 84) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5816,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z6922,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4726 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1207,(R Z5282 u120 120),Z1207,Z1207⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨Z3417,(R (R Z7102 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z473,(R (R Z4804 u12 12) u76 76),Z473,Z473⟩,⟨Z1412,Z5505,Z1412,Z1412⟩,⟨Z2493,Z6468,Z2493,Z2493⟩,⟨Z3645,Z7412,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4878 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1744 114),(R Z5651 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2767,Z6793,Z2767,Z2767⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7636,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4379,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5115 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6949,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z298,(R (R Z4749 u12 12) u76 76),Z298,Z298⟩,⟨(R u121 Z1277 121),(R Z5337 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,Z6204,Z2256,Z2256⟩,⟨Z3472,(R Z7199 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z519,(R (R Z4822 u12 12) u76 76),Z519,Z519⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5541,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6560 u111 111),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z7495,Z3713,Z3713⟩⟩,⟨⟨Z800,(R (R Z4900 u12 12) u76 76),Z800,Z800⟩,⟨Z1791,Z5689,Z1791,Z1791⟩,⟨Z2831,(R (R Z6813 u40 40) u104 104),Z2831,Z2831⟩,⟨(R (R Z4011 u12 12) u76 76),Z7708,(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5157 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z5956,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6997,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z334,(R (R (R Z4767 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨(R Z1338 u122 122),(R Z5415 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2294 u76 76),(R Z6284 u111 111),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3533,(R (R Z7283 u40 40) u104 104),Z3533,Z3533⟩⟩,⟨⟨Z635,(R (R Z4839 u12 12) u76 76),Z635,Z635⟩,⟨(R u95 (R Z1600 u87 87) 95),(R Z5578 u120 120),(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,⟨(R Z2635 u52 52),Z6718,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R (R Z7547 u40 40) u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z851 65),Z4964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5748,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z6840,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩,⟨(R (R (R Z4039 u12 12) u76 76) u120 120),(R (R Z7762 u40 40) u104 104),(R (R (R Z4039 u12 12) u76 76) u120 120),(R (R (R Z4039 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨Z164,Z4655,Z164,Z164⟩,⟨(R Z1128 u94 94),(R Z5188 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2183 u122 122),Z6028,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3352,Z7064,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4786 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5473,Z1377,Z1377⟩,⟨(R u126 Z2386 126),Z6372,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3577,Z7332,Z3577,Z3577⟩⟩,⟨⟨Z687,(R (R Z4859 u12 12) u76 76),Z687,Z687⟩,⟨(R u65 Z1694 65),Z5613,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2700 116),Z6751,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3859,Z7589,Z3859,Z3859⟩⟩,⟨⟨(R Z911 u84 84),(R Z5051 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1899,(R Z5786 u120 120),Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z6880,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4115,(R (R Z7845 u40 40) u104 104),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4251,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,(R (R Z5085 u84 84) u120 120),Z975,Z975⟩,⟨Z1969,Z5828,Z1969,Z1969⟩,⟨(R u121 Z3058 121),(R (R Z6927 u40 40) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z269,(R (R (R Z4733 u12 12) u76 76) u84 84),Z269,Z269⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5295 u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2239,Z6124,Z2239,Z2239⟩,⟨Z3427,Z7122,Z3427,Z3427⟩⟩,⟨⟨Z485,(R (R Z4809 u12 12) u76 76),Z485,Z485⟩,⟨(R Z1420 u12 12),Z5512,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6492,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3653,Z7447,Z3653,Z3653⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4882 u12 12) u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u114 Z1752 114),(R Z5669 u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6798,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7651,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,(R Z5126 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2022 71),(R Z5850 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z6955,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1288,Z5356,Z1288,Z1288⟩,⟨Z2271,(R Z6224 u111 111),Z2271,Z2271⟩,⟨Z3498,(R (R Z7210 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4826 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1485 95),Z5551,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u116 (R u114 Z2589 114) 116),(R Z6644 u111 111),(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3735,Z7500,Z3735,Z3735⟩⟩,⟨⟨(R Z807 u76 76),(R Z4910 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1803,Z5698,Z1803,Z1803⟩,⟨Z2840,Z6818,Z2840,Z2840⟩,⟨(R (R Z4016 u12 12) u76 76),(R (R Z7723 u40 40) u104 104),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4579 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5167 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z5972,Z2136,Z2136⟩,⟨Z3318,(R (R Z7027 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4771 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1349,Z5424,Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u61 61),Z6304,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z7297,Z3547,Z3547⟩⟩,⟨⟨Z650,(R (R Z4844 u12 12) u76 76),Z650,Z650⟩,⟨(R u95 (R Z1605 u87 87) 95),Z5582,(R u95 (R Z1605 u87 87) 95),(R u95 (R Z1605 u87 87) 95)⟩,⟨(R u116 Z2643 116),Z6730,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3808,(R (R Z7560 u40 40) u104 104),Z3808,Z3808⟩⟩,⟨⟨Z859,(R Z4988 u120 120),Z859,Z859⟩,⟨(R u116 Z1858 116),(R Z5758 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2945 57),Z6844,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4044 u12 12) u76 76),(R (R Z7798 u40 40) u104 104),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4668,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5205 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z6044,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3372,Z7072,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4790 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1386 95),Z5483,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u126 Z2393 126),Z6400,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3585,(R (R Z7357 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4864 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5629 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R (R Z6759 u40 40) u104 104),Z2735,Z2735⟩,⟨Z3863,Z7593,Z3863,Z3863⟩⟩,⟨⟨Z924,(R Z5055 u120 120),Z924,Z924⟩,⟨Z1908,Z5792,Z1908,Z1908⟩,⟨(R u57 Z3019 57),Z6891,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4136 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4176 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5061 u84 84),Z942,Z942⟩,⟨Z1921,Z5800,Z1921,Z1921⟩,⟨(R u57 Z3031 57),Z6901,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4704,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨Z2207,Z6064,Z2207,Z2207⟩,⟨Z3384,Z7078,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4797 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z5492,Z1398,Z1398⟩,⟨Z2407,Z6428,Z2407,Z2407⟩,⟨Z3595,(R (R Z7391 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z705,(R (R Z4869 u12 12) u76 76),Z705,Z705⟩,⟨Z1714,Z5643,Z1714,Z1714⟩,⟨Z2746,(R Z6776 u111 111),Z2746,Z2746⟩,⟨Z3881,(R (R Z7613 u40 40) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4304 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z5100 u84 84),Z984,Z984⟩,⟨Z1975,Z5833,Z1975,Z1975⟩,⟨(R (R Z3095 u52 52) u58 58),Z6936,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z290,(R (R Z4740 u12 12) u76 76),Z290,Z290⟩,⟨(R u57 Z1248 57),(R Z5307 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨Z3446,(R (R Z7147 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4814 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5523,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u57 Z2522 57),(R (R Z6516 u40 40) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3674,(R (R (R Z7480 u40 40) u104 104) u111 111),Z3674,Z3674⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4888 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u114 Z1758 114),(R Z5677 u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2818 126),Z6805,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3998 u12 12) u76 76),Z7690,(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4478,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),(R (R Z5145 u84 84) u120 120),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2095 57),(R Z5866 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z6977 u40 40) u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5379 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2280,Z6248,Z2280,Z2280⟩,⟨Z3517,(R (R Z7252 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z606,(R (R Z4831 u12 12) u76 76),Z606,Z606⟩,⟨(R u95 Z1583 95),Z5562,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u116 (R u114 Z2599 114) 116),(R (R (R Z6680 u40 40) u104 104) u111 111),(R u116 (R u114 Z2599 114) 116),(R u116 (R u114 Z2599 114) 116)⟩,⟨Z3756,Z7515,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1816,Z5704,Z1816,Z1816⟩,⟨(R Z2872 u120 120),Z6831,(R Z2872 u120 120),(R Z2872 u120 120)⟩,⟨(R (R Z4024 u12 12) u76 76),Z7747,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4610 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5175 u84 84) u120 120),Z1114,Z1114⟩,⟨Z2164,Z5992,Z2164,Z2164⟩,⟨Z3323,Z7054,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4776 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u31 31),Z5445,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2345 u111 111),(R (R Z6332 u40 40) u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3566,Z7303,Z3566,Z3566⟩⟩,⟨⟨Z657,(R (R Z4849 u12 12) u76 76),Z657,Z657⟩,⟨(R u95 Z1640 95),Z5587,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2648 116),Z6737,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3833,Z7578,Z3833,Z3833⟩⟩,⟨⟨(R Z888 u50 50),Z5032,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6866 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4076,(R (R Z7823 u40 40) u104 104),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4188 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5066 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1931,Z5812,Z1931,Z1931⟩,⟨(R u121 Z3045 121),Z6918,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4716,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1200,Z5266,Z1200,Z1200⟩,⟨Z2223,(R Z6092 u111 111),Z2223,Z2223⟩,⟨Z3390,(R (R Z7090 u40 40) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z459,(R (R Z4801 u12 12) u76 76),Z459,Z459⟩,⟨Z1405,Z5501,Z1405,Z1405⟩,⟨Z2426,Z6452,Z2426,Z2426⟩,⟨Z3632,Z7400,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4874 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5648,Z1740,Z1740⟩,⟨Z2758,Z6783,Z2758,Z2758⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R Z7626 u40 40) u104 104),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4360 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5112 u84 84) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z6941 u40 40) u104 104),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z295,(R (R Z4746 u12 12) u76 76),Z295,Z295⟩,⟨(R u121 Z1271 121),Z5312,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2250,Z6188,Z2250,Z2250⟩,⟨Z3469,(R (R (R Z7164 u40 40) u104 104) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4818 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5538,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6548,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩,⟨⟨Z794,(R (R Z4897 u12 12) u76 76),Z794,Z794⟩,⟨Z1773,(R Z5684 u120 120),Z1773,Z1773⟩,⟨Z2828,Z6810,Z2828,Z2828⟩,⟨(R (R Z4004 u12 12) u76 76),Z7696,(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4535,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5153 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5870 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6987 u40 40) u104 104),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z5398,Z1328,Z1328⟩,⟨(R Z2291 u76 76),Z6268,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3527,(R Z7269 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z626,(R (R Z4836 u12 12) u76 76),Z626,Z626⟩,⟨(R u95 Z1592 95),Z5570,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3787,(R (R Z7526 u40 40) u104 104),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),(R Z4949 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R (R Z2876 u87 87) u120 120),Z6835,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,⟨(R (R Z4035 u12 12) u76 76),(R (R Z7754 u40 40) u104 104),(R (R Z4035 u12 12) u76 76),(R (R Z4035 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R Z4639 u120 120),Z160,Z160⟩,⟨(R Z1124 u94 94),(R Z5185 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2175,(R (R Z6012 u40 40) u104 104),Z2175,Z2175⟩,⟨Z3331,Z7061,Z3331,Z3331⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4782 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u95 Z1372 95),(R Z5461 u120 120),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u126 Z2380 126),Z6356,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7324,Z3572,Z3572⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4856 u12 12) u76 76) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5605 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6748,Z2665,Z2665⟩,⟨Z3841,(R (R Z7583 u40 40) u104 104),Z3841,Z3841⟩⟩,⟨⟨(R u114 Z908 114),(R Z5048 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1895,(R Z5783 u120 120),Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R (R (R Z6875 u40 40) u104 104) u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4105,(R (R Z7833 u40 40) u104 104),Z4105,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4221,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z5071 u84 84),Z971,Z971⟩,⟨Z1955,(R Z5820 u120 120),Z1955,Z1955⟩,⟨(R u121 Z3055 121),Z6924,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z247,(R Z4727 u120 120),Z247,Z247⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R Z2236 u111 111),Z6112,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3422,Z7103,Z3422,Z3422⟩⟩,⟨⟨Z476,(R (R Z4805 u12 12) u76 76),Z476,Z476⟩,⟨(R Z1415 u12 12),(R Z5506 u120 120),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6472,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3647,Z7430,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4879 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1746 114),Z5652,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2769,Z6794,Z2769,Z2769⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7638 u40 40) u104 104),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4408,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5123 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5847 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6951,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4750 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),Z5340,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z6208,Z2259,Z2259⟩,⟨Z3488,Z7202,Z3488,Z3488⟩⟩,⟨⟨Z535,(R (R (R Z4823 u12 12) u76 76) u120 120),Z535,Z535⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5546,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u121 Z2550 121),Z6568,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,(R (R Z7496 u40 40) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z804,(R (R (R Z4901 u12 12) u76 76) u120 120),Z804,Z804⟩,⟨Z1793,(R Z5690 u120 120),Z1793,Z1793⟩,⟨Z2836,Z6814,Z2836,Z2836⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7713 u40 40) u104 104),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4551,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5161 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7000,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4768 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5416 u120 120),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3534,(R Z7291 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z646,(R (R Z4840 u12 12) u76 76),Z646,Z646⟩,⟨(R u95 (R Z1601 u87 87) 95),Z5579,(R u95 (R Z1601 u87 87) 95),(R u95 (R Z1601 u87 87) 95)⟩,⟨(R Z2637 u52 52),Z6719,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,Z7548,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),(R Z5750 u120 120),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2939 57),Z6841,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4040 u12 12) u76 76) u120 120),(R Z7763 u111 111),(R (R (R Z4040 u12 12) u76 76) u120 120),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4661 u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5189 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u122 122),Z6032,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3353,Z7067,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4787 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1378 95),Z5476,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2388 126),Z6376,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,Z7342,Z3579,Z3579⟩⟩,⟨⟨Z689,(R (R Z4860 u12 12) u76 76),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5614 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u114 Z2706 114) 116),Z6753,(R u116 (R u114 Z2706 114) 116),(R u116 (R u114 Z2706 114) 116)⟩,⟨Z3860,Z7590,Z3860,Z3860⟩⟩,⟨⟨Z917,Z5052,Z917,Z917⟩,⟨Z1902,(R Z5787 u120 120),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6882 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4272,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5089 u84 84),Z976,Z976⟩,⟨(R Z1971 u104 104),(R Z5829 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,(R (R Z4734 u12 12) u76 76),Z270,Z270⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5296,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2240 u111 111),Z6128,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3428,(R (R Z7123 u40 40) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z486,(R (R (R Z4810 u12 12) u76 76) u120 120),Z486,Z486⟩,⟨Z1421,Z5516,Z1421,Z1421⟩,⟨(R (R Z2506 u104 104) u128 128),Z6496,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3661,(R (R Z7448 u40 40) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4884 u12 12) u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1753,Z5672,Z1753,Z1753⟩,⟨(R u126 Z2806 126),Z6799,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R (R Z3990 u12 12) u76 76),(R (R Z7662 u40 40) u104 104),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4458 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5129 u84 84),Z1056,Z1056⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5851 u120 120),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6959,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1302,Z5366,Z1302,Z1302⟩,⟨Z2273,Z6232,Z2273,Z2273⟩,⟨Z3501,Z7216,Z3501,Z3501⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4827 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1487 95),Z5555,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u116 (R u114 Z2590 114) 116),Z6652,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3737,Z7502,Z3737,Z3737⟩⟩,⟨⟨(R Z809 u76 76),(R Z4913 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1805,(R Z5699 u120 120),Z1805,Z1805⟩,⟨Z2862,Z6819,Z2862,Z2862⟩,⟨(R (R Z4019 u12 12) u76 76),(R (R Z7726 u40 40) u104 104),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5168 u84 84),Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z5976,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R (R Z7030 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4772 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u31 31),(R Z5428 u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6308,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3548,Z7299,Z3548,Z3548⟩⟩,⟨⟨Z651,(R (R Z4845 u12 12) u76 76),Z651,Z651⟩,⟨Z1606,Z5583,Z1606,Z1606⟩,⟨(R u116 Z2644 116),Z6732,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3809,(R Z7561 u111 111),Z3809,Z3809⟩⟩,⟨⟨Z864,Z4989,Z864,Z864⟩,⟨Z1859,Z5759,Z1859,Z1859⟩,⟨(R u57 Z2946 57),Z6847,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4046 u12 12) u76 76),(R (R Z7808 u40 40) u104 104),(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4695,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5219 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,⟨Z3373,Z7074,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4792 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5484,Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z6404,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,Z7358,Z3589,Z3589⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4865 u12 12) u76 76) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6761 u111 111),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3864,Z7596,Z3864,Z3864⟩⟩,⟨⟨Z926,Z5056,Z926,Z926⟩,⟨Z1909,(R Z5793 u120 120),Z1909,Z1909⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4178 u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5062 u84 84),Z943,Z943⟩,⟨Z1922,Z5801,Z1922,Z1922⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1194,Z5246,Z1194,Z1194⟩,⟨Z2210,Z6076,Z2210,Z2210⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4798 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1399,Z5493,Z1399,Z1399⟩,⟨Z2409,(R (R Z6432 u40 40) u104 104),Z2409,Z2409⟩,⟨Z3596,(R Z7392 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4871 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R Z5644 u120 120),Z1723,Z1723⟩,⟨Z2748,Z6779,Z2748,Z2748⟩,⟨(R (R Z3895 u12 12) u76 76),Z7614,(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4307,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z987,(R Z5107 u84 84),Z987,Z987⟩,⟨(R Z1976 u104 104),Z5834,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z3105 116),Z6938,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z292,(R (R Z4742 u12 12) u76 76),Z292,Z292⟩,⟨(R u121 Z1265 121),Z5309,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6176,Z2245,Z2245⟩,⟨Z3451,(R (R Z7153 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z491,(R (R Z4815 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1443 u76 76),Z5525,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6524 u111 111),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3675,(R (R Z7482 u40 40) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4894 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1760,Z5678,Z1760,Z1760⟩,⟨Z2825,Z6806,Z2825,Z2825⟩,⟨(R (R Z3999 u12 12) u76 76),Z7691,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4484,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u87 87),(R Z5146 u84 84),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2112 121),(R Z5867 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6978,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1316,(R Z5387 u120 120),Z1316,Z1316⟩,⟨Z2282,Z6252,Z2282,Z2282⟩,⟨Z3519,Z7253,Z3519,Z3519⟩⟩,⟨⟨Z609,(R (R Z4833 u12 12) u76 76),Z609,Z609⟩,⟨(R u95 Z1585 95),(R Z5563 u120 120),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u116 (R u114 Z2602 114) 116),(R (R Z6688 u40 40) u104 104),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3757,(R (R Z7517 u40 40) u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z823 1),Z4929,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5706 u120 120),Z1817,Z1817⟩,⟨(R (R Z2873 u87 87) u120 120),Z6832,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,⟨(R (R Z4030 u12 12) u76 76),(R (R Z7749 u40 40) u104 104),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4614,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5176 u84 84),Z1115,Z1115⟩,⟨Z2166,Z6000,Z2166,Z2166⟩,⟨Z3324,Z7055,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4779 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u95 Z1368 95),Z5447,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2346,(R Z6340 u111 111),Z2346,Z2346⟩,⟨Z3568,(R Z7304 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z663,(R (R Z4850 u12 12) u76 76),Z663,Z663⟩,⟨Z1649,Z5588,Z1649,Z1649⟩,⟨(R u116 Z2649 116),(R (R Z6743 u40 40) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3835,Z7580,Z3835,Z3835⟩⟩,⟨⟨(R u114 Z897 114),(R Z5039 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1879,Z5779,Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R (R Z6869 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4092,(R (R (R Z7824 u40 40) u104 104) u111 111),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4201,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5814 u120 120),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4723 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨Z2224,Z6100,Z2224,Z2224⟩,⟨Z3413,Z7091,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4802 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1407,(R Z5503 u120 120),Z1407,Z1407⟩,⟨Z2454,Z6456,Z2454,Z2454⟩,⟨Z3642,Z7401,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4875 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1741 114),Z5649,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2761,Z6786,Z2761,Z2761⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7627 u111 111),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R Z5113 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z5844 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6942,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4747 u12 12) u76 76),Z296,Z296⟩,⟨(R u121 Z1274 121),Z5320,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2253,Z6192,Z2253,Z2253⟩,⟨Z3470,Z7175,Z3470,Z3470⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4819 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R Z5539 u120 120),Z1447,Z1447⟩,⟨(R u121 Z2544 121),(R (R Z6552 u40 40) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,Z7491,Z3710,Z3710⟩⟩,⟨⟨Z798,(R (R (R Z4898 u12 12) u76 76) u120 120),Z798,Z798⟩,⟨Z1787,Z5686,Z1787,Z1787⟩,⟨Z2829,Z6811,Z2829,Z2829⟩,⟨(R (R Z4008 u12 12) u76 76),Z7705,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4539,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5154 u84 84) u120 120),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z5871,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6988,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5400 u120 120),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2292 u76 76),Z6272,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3530,(R (R Z7273 u40 40) u104 104),Z3530,Z3530⟩⟩,⟨⟨Z629,(R (R Z4837 u12 12) u76 76),Z629,Z629⟩,⟨(R u95 Z1595 95),Z5571,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3789,Z7527,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),Z4962,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z5744 u120 120),Z1827,Z1827⟩,⟨(R Z2877 u87 87),(R Z6836 u111 111),(R Z2877 u87 87),(R Z2877 u87 87)⟩,⟨(R (R Z4036 u12 12) u76 76),(R (R Z7759 u40 40) u104 104),(R (R Z4036 u12 12) u76 76),(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4643,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5186 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,Z6016,Z2177,Z2177⟩,⟨Z3339,Z7062,Z3339,Z3339⟩⟩,⟨⟨Z387,(R (R Z4783 u12 12) u76 76),Z387,Z387⟩,⟨(R u95 Z1373 95),Z5462,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2382 126),Z6360,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3574,Z7328,Z3574,Z3574⟩⟩,⟨⟨Z679,(R (R Z4857 u12 12) u76 76),Z679,Z679⟩,⟨(R u65 Z1689 65),Z5606,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u114 Z2694 114) 116),Z6749,(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,⟨Z3854,Z7584,Z3854,Z3854⟩⟩,⟨⟨(R u114 Z909 114),Z5049,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,Z5784,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R (R Z6877 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4108,(R (R (R Z7834 u40 40) u104 104) u111 111),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,(R Z5072 u84 84),Z972,Z972⟩,⟨Z1957,Z5821,Z1957,Z1957⟩,⟨(R u121 Z3056 121),Z6925,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z267,Z4731,Z267,Z267⟩,⟨(R (R Z1229 u84 84) u87 87),Z5288,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2237 u111 111),Z6116,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3424,Z7112,Z3424,Z3424⟩⟩,⟨⟨Z483,(R (R Z4806 u12 12) u76 76),Z483,Z483⟩,⟨Z1416,(R Z5507 u120 120),Z1416,Z1416⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6476 u40 40) u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3649,Z7440,Z3649,Z3649⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1749,(R Z5660 u120 120),Z1749,Z1749⟩,⟨Z2770,Z6795,Z2770,Z2770⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),Z7639,(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4415,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5124 u84 84) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z6952,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1280 121),(R Z5349 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z6212,Z2269,Z2269⟩,⟨Z3489,Z7203,Z3489,Z3489⟩⟩,⟨⟨Z538,(R (R Z4824 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),Z5547,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R (R Z6612 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3719,Z7497,Z3719,Z3719⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4902 u12 12) u76 76) u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1796,Z5691,Z1796,Z1796⟩,⟨Z2837,(R Z6815 u111 111),Z2837,Z2837⟩,⟨(R (R Z4014 u12 12) u76 76),Z7714,(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z87,Z4554,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5162 u84 84) u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7011 u40 40) u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4769 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5417,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2310,Z6296,Z2310,Z2310⟩,⟨Z3545,Z7293,Z3545,Z3545⟩⟩,⟨⟨Z647,(R (R Z4841 u12 12) u76 76),Z647,Z647⟩,⟨(R u95 (R Z1603 u87 87) 95),Z5580,(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,⟨(R u116 Z2640 116),Z6720,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3805,(R (R Z7557 u40 40) u104 104),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z854 65),(R Z4976 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1852 116),(R Z5751 u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2940 57),Z6842,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4042 u12 12) u76 76),Z7765,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4663 u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5190 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),Z6036,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4788 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1379 95),(R Z5478 u120 120),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2390 126),Z6380,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3581,Z7346,Z3581,Z3581⟩⟩,⟨⟨Z691,(R (R Z4861 u12 12) u76 76),Z691,Z691⟩,⟨(R u65 Z1698 65),Z5617,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z6754,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨Z3861,Z7591,Z3861,Z3861⟩⟩,⟨⟨Z919,Z5053,Z919,Z919⟩,⟨Z1903,Z5788,Z1903,Z1903⟩,⟨(R (R u121 Z2964 121) u122 122),Z6887,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4284,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z5092 u84 84),Z978,Z978⟩,⟨(R Z1972 u104 104),Z5830,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z3060 121),Z6932,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z287,(R (R Z4736 u12 12) u76 76),Z287,Z287⟩,⟨Z1235,Z5297,Z1235,Z1235⟩,⟨(R Z2241 u111 111),Z6148,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3441,Z7124,Z3441,Z3441⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4811 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1424,(R Z5518 u120 120),Z1424,Z1424⟩,⟨Z2507,Z6504,Z2507,Z2507⟩,⟨Z3663,(R (R Z7463 u40 40) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R Z4885 u12 12) u76 76),Z758,Z758⟩,⟨(R u114 Z1754 114),Z5673,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u126 Z2807 126),(R (R Z6801 u40 40) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z3992 u12 12) u76 76),(R (R Z7668 u40 40) u104 104),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4460 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R Z5131 u84 84),Z1058,Z1058⟩,⟨Z2083,Z5852,Z2083,Z2083⟩,⟨Z3211,Z6967,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5370 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2274,Z6236,Z2274,Z2274⟩,⟨Z3503,Z7227,Z3503,Z3503⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4828 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1498 u94 94),(R Z5556 u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u114 Z2593 114),(R (R Z6656 u40 40) u104 104),(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3738,(R (R Z7507 u40 40) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R Z810 u76 76),(R Z4917 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1813,Z5701,Z1813,Z1813⟩,⟨Z2863,(R (R Z6824 u40 40) u104 104),Z2863,Z2863⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7731 u111 111),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4590,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z5169 u84 84) u120 120),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z5980,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R Z7031 u111 111),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4773 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u31 31),Z5429,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R (R Z4846 u12 12) u76 76) u120 120),Z652,Z652⟩,⟨Z1623,(R Z5584 u120 120),Z1623,Z1623⟩,⟨(R u116 Z2645 116),Z6733,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3823,(R Z7565 u111 111),Z3823,Z3823⟩⟩,⟨⟨Z875,(R Z4999 u120 120),Z875,Z875⟩,⟨(R u116 Z1860 116),(R Z5765 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2947 57),(R (R Z6858 u40 40) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4047 u12 12) u76 76),(R (R (R Z7809 u40 40) u104 104) u111 111),(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4699 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6052,Z2194,Z2194⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4794 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5485 u120 120),Z1394,Z1394⟩,⟨Z2396,Z6408,Z2396,Z2396⟩,⟨Z3591,(R Z7374 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4866 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5635 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6764,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3866,Z7605,Z3866,Z3866⟩⟩,⟨⟨Z938,(R Z5057 u84 84),Z938,Z938⟩,⟨Z1914,Z5794,Z1914,Z1914⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4154 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30416 ok30416)
